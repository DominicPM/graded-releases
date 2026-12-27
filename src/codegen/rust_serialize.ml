[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

module Files = Map.Make (String)

let emit ~control ~linker program =
  let notices = ref [] in
  (* A reference to a source constructor names its target spelling, such as
     [None] for the absent value of a native option. *)
  let linker = constructor_linker linker program.constructor_links in
  let scope = ref (Target_path.scope Rust ~declared:[]) in
  (* An absolute path, written with a leading [::] or from the crate root, is
     spelt as briefly as the current module allows; other generated items are
     written relative already. *)
  let at_root = ref true in
  let spell namespace name =
    (* The crate root already names its own items. *)
    if !at_root && String.starts_with ~prefix:"crate::" name then String.sub name 7 (String.length name - 7)
    else if String.starts_with ~prefix:"::" name || String.starts_with ~prefix:"crate::" name then
      Target_path.render !scope (Target_path.path namespace
        (List.filter (( <> ) "") (String.split_on_char ':' name)))
    else name in
  (* An item of the crate root's link module, which holds the values of
     recursive fields. *)
  let link_item name = "crate::" ^ program.link ^ "::" ^ name in
  (* The file and module of the item being printed, whose type names apply. *)
  let printing = ref ("", []) in
  (* The callable field types that the definition being printed writes by
     their field's name within a tuple. *)
  let renamed = ref [] in
  let component value = Option.value (List.assoc_opt value !renamed) ~default:value in
  (* Clippy's score of a type as written, by its [type_complexity] lint: a
     path, tuple or slice costs ten for each level it is nested at, a
     reference one, and a trait object twenty without nesting further; a
     callable's arguments are one tuple. An item writing a type above the
     lint's threshold of 250 carries the lint's [allow]: stable Rust cannot
     alias an [impl Fn] result, and an alias for any other such type would
     invent a name the source theory does not have. *)
  let rec complexity nest = function
    | Parameter _ -> 10 * nest
    (* A type written by its alias is one path. *)
    | Named _ as named when List.mem_assoc (fst !printing, snd !printing, named) program.aliases -> 10 * nest
    | Tuple fields ->
        List.fold_left (fun total field ->
            total + if List.mem_assoc field !renamed then 10 * (nest + 1) else complexity (nest + 1) field)
          (10 * nest) fields
    | Named (_, parameters) ->
        List.fold_left (fun total parameter -> total + complexity (nest + 1) parameter) (10 * nest) parameters
    | Boxed value | Slice value -> 10 * nest + complexity (nest + 1) value
    | Shared value -> 1 + complexity nest value
    | Callable ([argument], Tuple []) -> 10 * nest + complexity (nest + 1) argument
    | Callable (arguments, result) -> 10 * nest + 20 * (nest + 1) + callable_complexity (nest + 1) arguments result
    | Opaque (arguments, result) -> callable_complexity nest arguments result
  and callable_complexity nest arguments result =
    List.fold_left (fun total argument -> total + complexity (nest + 1) argument) (10 * nest) arguments +
      complexity nest result in
  (* Clippy scores the types of signatures, fields and local bindings, not
     those of generic bounds, which [noting] excludes. *)
  let most_complex = ref 0 and noting = ref true in
  let note value = if !noting then most_complex := max !most_complex (complexity 1 value) in
  let rec ty = function
    | Parameter name -> name
    | Named _ as named when List.mem_assoc (fst !printing, snd !printing, named) program.aliases ->
        List.assoc (fst !printing, snd !printing, named) program.aliases
    | (Named _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _) as value -> note value; written value
  (* A type as written, without the name it may have as a whole. *)
  and written = function
    | Parameter name -> name
    | Callable ([argument], Tuple []) -> spell Type ("crate::" ^ program.predicate) ^ "<" ^ ty argument ^ ">"
    | Named (name, []) -> spell Type name
    | Named (name, parameters) -> spell Type name ^ "<" ^ String.concat ", " (List.map ty parameters) ^ ">"
    | Tuple [field] -> "(" ^ ty (component field) ^ ",)"
    | Tuple fields -> "(" ^ String.concat ", " (List.map (fun field -> ty (component field)) fields) ^ ")"
    | Boxed value -> spell Type (link_item "Link") ^ "<" ^ ty value ^ ">"
    | Shared value -> "&" ^ ty value
    | Slice value -> "[" ^ ty value ^ "]"
    | Callable (arguments, result) -> spell Type "::std::rc::Rc" ^ "<dyn " ^ callable arguments result ^ ">"
    | Opaque (arguments, result) -> "impl " ^ callable arguments result
  and callable arguments result =
    spell Type "::std::ops::Fn" ^ "(" ^ String.concat ", " (List.map ty arguments) ^ ")" ^
      (match[@warning "-4"] result with Tuple [] -> "" | _ -> " -> " ^ ty result) in
  let generics parameters = if parameters = [] then "" else "<" ^ String.concat ", " parameters ^ ">" in
  let marker parameters = spell Type "::std::marker::PhantomData" ^ "<" ^
    (match parameters with [parameter] -> parameter | _ -> "(" ^ String.concat ", " parameters ^ ")") ^ ">" in
  let visibility = function Layout.Public -> "pub " | Crate -> "pub(crate) " | Private -> "" in
  let open Pretty in
  (* The layout follows rustfmt's defaults: a 100-column margin, call
     arguments on one line only within 60 columns, struct literal fields
     within 18, and a one-line [if] within 50. *)
  (* The columns a laid-out line takes, counting each Unicode scalar once. *)
  let columns line = let count = ref 0 in
    String.iter (fun character -> if Char.code character land 0xC0 <> 0x80 then incr count) line; !count in
  let first_line_fits ~indent ~column ~margin document = match layout_lines ~indent ~column ~margin document with
    | first :: _ -> columns first <= margin
    | [] -> true in
  (* An item of a vertical list is laid out within one column less, leaving
     room for its comma. *)
  let delimited ?(trailing = true) opening closing limit items =
    (* An item on one line leaves room for its comma; one broken over lines
       ends in a closing bracket, so the room is not taken from every line
       of every list it is nested in. *)
    let comma_room item = choose (fun ~indent:_ ~column ~margin ->
        match flat_width item with
        | Some width when column + width + 1 > margin && column + width <= margin -> narrow 1 item
        | _ -> item) in
    let vertical = text opening ^^ nest 4 (hardline ^^ separate (text "," ^^ hardline) (List.map comma_room items) ^^
      (if trailing then text "," else empty)) ^^ hardline ^^ text closing in
    match flat_width (separate (text ", ") items) with
    | Some width when width <= limit ->
        group (text opening ^^ nest 4 (cut ^^ separate (text "," ^^ space) items ^^
          (if trailing then if_broken (text ",") empty else empty)) ^^ cut ^^ text closing)
    | _ -> vertical in
  (* A type too wide for its line breaks as rustfmt breaks it: a generic
     type's arguments, or a tuple's fields, one per line; a tuple's fields
     share a line only within the 60 columns of a call's arguments. *)
  let rec type_document value = note value; match value with
    | Named (name, (_ :: _ as parameters)) ->
        text (spell Type name) ^^ delimited "<" ">" max_int (List.map type_document parameters)
    | Tuple (_ :: _ :: _ as fields) -> delimited "(" ")" 60 (List.map (fun field -> type_document (component field)) fields)
    | (Parameter _ | Named _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _) as other -> text (ty other) in
  let block items =text "{" ^^ nest 4 (hardline ^^ separate hardline items) ^^ hardline ^^ text "}" in
  (* The callback parameters of the definition being printed that a call
     may take as they stand: one called at most once, or held by reference. *)
  let passable = ref Locals.empty in
  (* The place a borrowed operand reads, for a method call's receiver. *)
  let place = function Borrow value -> value | (Local _ | Callback _ | Owned_callback _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> value in
  (* The documents of the definition being printed, kept by the identity of
     their values. A call's sole argument is laid out both as it stands and
     overflowed, and each lays out that argument's own sole argument again,
     so that a chain of such calls would otherwise be printed in time
     exponential in its depth. Those of the values that one more column
     follows are kept apart. *)
  let module Printed = Hashtbl.Make (struct
      type t = expression
      let equal = ( == )
      let hash = Hashtbl.hash
    end) in
  let printed = Printed.create 64 and trailed_printed = Printed.create 64 in
  (* A binding that opens what a Boolean chain, a comparison, a negation or
     a condition evaluates first is made before the whole, which evaluates
     it first anyway: a block can open neither an expression statement nor,
     as Clippy wants, a condition. *)
  let rec lifted value = match value with
    | Conjoin (first, second) -> opened (fun first -> Conjoin (first, second)) first
    | Disjoin (first, second) -> opened (fun first -> Disjoin (first, second)) first
    | Equal (first, second) -> opened (fun first -> Equal (first, second)) first
    | Negate operand -> opened (fun operand -> Negate operand) operand
    | Conditional (condition, yes, no) -> opened (fun condition -> Conditional (condition, yes, no)) condition
    | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
    | Decimal_string _ | Integer_literal _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _
    | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _
    | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> value
  and opened rebuild operand = match lifted operand with
    | Let (local, bound, body) -> Let (local, bound, lifted (rebuild body))
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Match _ | Vector _) as operand -> rebuild operand in
  let binding_first value = match lifted value with Let _ -> true | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Match _ | Vector _ -> false in
  let rec expression value = match Printed.find_opt printed value with
    | Some document -> document
    | None -> let document = printed_expression value in Printed.replace printed value document; document
  and printed_expression value =
    Search_control.step control;
    match[@warning "-4"] value with
    | Decimal_string digits -> text (Printf.sprintf "%S" digits)
    | Integer_literal digits -> text digits
    (* A link moved out of gives up the value it holds. *)
    | Local local -> text (if local.boxed then local.name ^ ".into_inner()" else local.name)
    | Callback local | Owned_callback local -> text local.name
    | Borrow value -> text "&" ^^ in_place value
    | Dereference value -> text "*" ^^ expression value
    | Reference name -> text (spell Value name)
    | Boolean value -> text (string_of_bool value)
    | Convert (path, _, value) -> call (spell Value path) [value]
    | Normalize_unsigned (storage, value) ->
        let mask = match Rust_word.literal storage ~decimal:"18446744073709551615" with
          | Ok mask -> Rust_word.render mask
          | Error _ -> Internal_error.violated "the largest 64-bit mask is a valid literal" in
        (* A normalization is only ever the value of a parameter's entry
           [let], which needs no parentheses around it. *)
        expression value ^^ text (" & " ^ mask)
    | (Conjoin _ | Disjoin _ | Equal _ | Negate _ | Conditional _) when binding_first value -> expression (lifted value)
    | Negate value -> text "!" ^^ boolean_operand 80 value
    | Conjoin _ ->
        let rec operands = function Conjoin (first, second) -> operands first @ operands second | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> [value] in
        binary "&&" 30 (operands value)
    | Disjoin _ ->
        let rec operands = function Disjoin (first, second) -> operands first @ operands second | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> [value] in
        binary "||" 20 (operands value)
    | Equal (first, second) -> binary "==" 41 [first; second]
    | Conditional (condition, yes, no) ->
        let broken = broken_conditional condition yes no in
        (match flat_width (flat_conditional condition yes no) with
         | Some width when width <= 50 -> group (if_broken broken (flat_conditional condition yes no))
         | _ -> broken)
    | List_empty -> text (spell Value "::std::collections::VecDeque::new" ^ "()")
    (* An option that is mapped or only tested is written with [Option]'s
       own methods. A function parameter called once, or held by reference,
       is passed to [map] itself rather than wrapped in a closure. *)
    | Match (value, ([_; _] as branches)) when Option.is_some (option_branches branches) ->
        let none, (some, present) = Internal_error.expected "option_branches" (option_branches branches) in
        Internal_error.expected "option_method" (option_method (receiver value) none some present)
    | Shared_callable value -> shared value
    | Closure _ | List_cons _ | List_match _ | Let _ | Match (_, [_]) | Vector ((Vector_set _ | Vector_push _ | Vector_modify _), _) ->
        (match statements value with [document] -> document | items -> block items)
    (* A read borrows its array, which a method call takes by reference. *)
    | Vector (Vector_get (path, index), [array; position]) ->
        call (spell Value path) [position] ^^
          text (".and_then(|" ^ index.name ^ "| ") ^^ receiver (place array) ^^ text (".get(" ^ index.name ^ ")).cloned()")
    | Vector (Vector_length path, [array]) ->
        text (spell Value path ^ "(") ^^ receiver (place array) ^^ text ".len())"
    | Vector (Vector_fold owned, [array; initial; combine]) ->
        chain (receiver (place array)) (if owned then [".into_iter()"] else [".iter()"; ".cloned()"])
          (call ".fold" [initial; combine])
    | Vector (Vector_scan (exists, owned), [list; test]) ->
        chain (receiver (place list)) (if owned then [".into_iter()"] else [".iter()"; ".cloned()"])
          (call (if exists then ".any" else ".all") [test])
    | Vector (Vector_make path, [count; entry]) ->
        (* The count is a borrowed local, so its conversion never breaks
           inside the macro. *)
        text "vec![" ^^ expression entry ^^ text ("; " ^ spell Value path ^ "(") ^^ expression count ^^
          text ").expect(\"an array longer than the address space\")]"
    | Vector _ -> Internal_error.violated "a native array operation other than construction is written by its own case"
    | Clone _ | Observation _ -> suffixed value
    (* A link bound by a pattern is already the link the constructor needs. *)
    | Box (Local local) when local.boxed -> text local.name
    | Box (Clone (Local local)) when local.boxed -> text (local.name ^ ".clone()")
    | Box value -> call (spell Value (link_item "Link::new")) [value]
    | Project (value, field, local) ->
        let base = match value with
          | Local _ | Reference _ | Call _ | Invoke _ | Invoke_value _ | Project _ | Clone _ | Box _ -> expression value
          | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Boolean _ | Decimal_string _
          | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
          | Normalize_unsigned _ | Word _ | Construct _ | List_cons _ | List_empty | List_match _
          | Observation _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> text "(" ^^ expression value ^^ text ")" in
        base ^^ text ("." ^ field ^ if local.boxed then ".into_inner()" else "")
    | Call (name, arguments) -> call (spell Value name) arguments
    | Word (value, operands) -> lines (Rust_word.render ~operands:(List.map ranked operands) value)
    | Invoke (local, arguments) -> call local.name arguments
    (* Only a call or a name may be called without parentheses. *)
    | Invoke_value ((Call _ | Invoke _ | Invoke_value _ | Reference _ | Local {boxed = false; _}) as value, arguments) ->
        called (expression value) arguments
    | Invoke_value (value, arguments) ->
        text "(" ^^ expression value ^^ text ")" ^^ delimited "(" ")" 60 (List.map trailed arguments)
    | Construct ({tuple = true; _}, [argument]) -> text "(" ^^ expression argument ^^ text ",)"
    | Construct ({tuple = true; _}, arguments) -> listed "(" ")" 60 arguments
    | Construct ({path; fields = Some fields; phantom; _}, arguments) ->
        let items = List.map2 (fun name value -> match value with
            | Local local when not local.boxed && local.name = name -> text name
            | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
            | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
            | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
            | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
            | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> text (name ^ ": ") ^^ trailed value) fields arguments
          @ Option.fold ~none:[] ~some:(fun name -> [text (name ^ ": " ^ spell Value "::std::marker::PhantomData")]) phantom in
        let path = spell Type path in
        let vertical = text (path ^ " {") ^^ nest 4 (hardline ^^ separate (text "," ^^ hardline) items ^^ text ",") ^^
          hardline ^^ text "}" in
        (match flat_width (separate (text ", ") items) with
         | Some width when width <= 18 -> group (if_broken vertical (text (path ^ " { ") ^^ separate (text ", ") items ^^ text " }"))
         | _ -> vertical)
    | Construct ({path; fields = None; phantom = Some _; _}, arguments) ->
        call (spell Value path) (arguments @ [Reference "::std::marker::PhantomData"])
    | Construct ({path; fields = None; _}, []) -> text (spell Value path)
    | Construct ({path; fields = None; _}, arguments) -> call (spell Value path) arguments
    | Match (value, branches) ->
        match_header value ^^
          block (List.map (fun (constructor, fields, body) -> arm (pattern constructor fields (uses body)) body) branches)
  (* The two arms of a match on a native option that [Option]'s own methods
     express. *)
  and option_branches branches = match branches with
    | [({option = Some false; _}, [], none); ({option = Some true; _}, [some], present)]
    | [({option = Some true; _}, [some], present); ({option = Some false; _}, [], none)]
      when Option.is_some (option_method empty none some present) -> Some (none, (some, present))
    | _ -> None
  (* Methods called in turn on a receiver, the last with arguments, laid
     out as rustfmt lays out a chain: on the receiver's line when the chain
     before its last call is within rustfmt's 60 columns of chain, the last
     call's first line ends there too, and it then takes five lines or no
     fewer than on a line of its own; otherwise each call after the
     receiver goes on a line of its own, a block deeper. *)
  and chain receiver methods last =
    let prefix = receiver ^^ concat (List.map text methods) in
    let together = prefix ^^ last in
    let vertical =
      receiver ^^ nest 4 (concat (List.map (fun name -> hardline ^^ text name) methods) ^^ hardline ^^ last) in
    choose (fun ~indent ~column ~margin ->
        match flat_width prefix, layout_lines ~indent ~column ~margin together with
        | None, _ -> together
        | Some width, (first :: _ as lines)
          when width < 60 && columns first - column <= 60 && columns first <= margin ->
            let alone = layout_lines ~indent:(indent + 4) ~column:(indent + 4) ~margin last in
            if List.length lines >= 5 || List.length alone >= List.length lines then together else vertical
        | _ -> vertical)
  (* An option only tested, kept, or mapped, written with [Option]'s own
     methods. A function parameter called once, or held by reference, is
     passed to [map] itself rather than wrapped in a closure. *)
  and option_method scrutinee none (some : local) present =
    if some.boxed then None else
    match[@warning "-4"] none, present with
    | Boolean false, Boolean true when not (Locals.mem some.id (uses present)) -> Some (scrutinee ^^ text ".is_some()")
    | Boolean true, Boolean false when not (Locals.mem some.id (uses present)) -> Some (scrutinee ^^ text ".is_none()")
    | Construct ({option = Some false; _}, []), Construct ({option = Some true; _}, [Local x]) when x.id = some.id -> Some scrutinee
    | Construct ({option = Some false; _}, []), Construct ({option = Some true; _}, [Invoke (f, [Local x])])
      when x.id = some.id && Locals.mem f.id !passable -> Some (scrutinee ^^ text (".map(" ^ f.name ^ ")"))
    | Construct ({option = Some false; _}, []), Construct ({option = Some true; _}, [mapped]) ->
        Some (option_closure scrutinee ".map" some (expression mapped))
    (* An option kept only when a test of its value passes is filtered by
       the test, which receives a reference to the value: it may only clone
       or borrow it. *)
    | Construct ({option = Some false; _}, []),
      Conditional (test, Construct ({option = Some true; _}, [Local x]), Construct ({option = Some false; _}, []))
      when x.id = some.id ->
        let exception Moved in
        let rec referenced value = match value with
          | Clone (Local local) when local.id = some.id -> value
          | Borrow (Local local) when local.id = some.id -> Local local
          | Local local when local.id = some.id -> raise Moved
          | value -> map_children referenced value in
        (match referenced test with
         | Invoke (f, [Local x]) when x.id = some.id && Locals.mem f.id !passable ->
             Some (scrutinee ^^ text (".filter(" ^ f.name ^ ")"))
         | test -> Some (option_closure scrutinee ".filter" some (expression test))
         | exception Moved -> None)
    | _ -> None
  (* An option's method taking a closure of its value. Too wide for its
     line, the call moves under the option, as rustfmt breaks a chain, and
     a closure body that does not fit after its parameters goes into a
     block. The call stays on the option's line, its body a block, when that
     line fits and the block takes five lines or more, or no more than the
     moved call. *)
  and option_closure scrutinee method_name (some : local) body =
        let opened = method_name ^ "(|" ^ some.name ^ "|" in
        let moved = group (scrutinee ^^ nest 4 (cut ^^ text opened ^^
          group (if_broken (text " {" ^^ nest 4 (hardline ^^ body) ^^ hardline ^^ text "}") (text " " ^^ body)) ^^
          text ")")) in
        let kept = scrutinee ^^ text (opened ^ " {") ^^ nest 4 (hardline ^^ body) ^^ hardline ^^ text "})" in
        choose (fun ~indent ~column ~margin ->
            match layout_lines ~indent ~column ~margin moved, layout_lines ~indent ~column ~margin kept with
            | _ :: (_ :: _ as call), (first :: _ as lines)
              when columns first <= margin && String.ends_with ~suffix:(opened ^ " {") first
                   && (List.length lines >= 5 || List.length call >= List.length lines) -> kept
            | _ -> moved)
  (* A field the body never reads is a wildcard. *)
  and pattern (constructor : constructor_ref) fields used =
    let field (local : local) = if Locals.mem local.id used then local.name else "_" in
    (* A struct pattern breaks one field per line beyond rustfmt's 18 columns. *)
    let path = spell (if Option.is_some constructor.fields then Type else Value) constructor.path in
    if constructor.tuple then
      text ("(" ^ String.concat ", " (List.map field fields) ^ (if List.length fields = 1 then ",)" else ")"))
    else match constructor.fields with
      | Some names ->
          (* A rest pattern [..] covers the fields the body never reads. *)
          let rest = Option.is_some constructor.phantom in
          let items = List.concat (List.map2 (fun name (local : local) -> match field local with
              | "_" when rest -> []
              | value -> [if name = value then name else name ^ ": " ^ value]) names fields)
            @ (if rest then [".."] else []) in
          if Pretty.flat_width (text (String.concat ", " items)) <= Some 18 then
            text (path ^ " { " ^ String.concat ", " items ^ " }")
          (* The rest pattern [..] ends the list without a comma. *)
          else text (path ^ " {") ^^ nest 4 (hardline ^^ separate hardline
              (List.map (fun item -> text (if item = ".." then item else item ^ ",")) items)) ^^ hardline ^^ text "}"
      | None ->
          let fields = List.map field fields @ (if Option.is_some constructor.phantom then ["_"] else []) in
          (* Too wide for its line, its fields go one per line. *)
          text path ^^ (if fields = [] then empty else delimited "(" ")" max_int (List.map text fields))
  (* The statements of a block: local definitions, and irrefutable matches
     written as them, run on into the block that encloses them, and a
     definition whose body only returns it is its value. *)
  and statements value = match[@warning "-4"] value with
    | (Conjoin _ | Disjoin _ | Equal _ | Negate _ | Conditional _) when binding_first value -> statements (lifted value)
    | Let (local, value, Local result) when local.id = result.id && not result.boxed -> statements value
    | Let (local, value, body) -> binding (text ("let " ^ local.name)) value :: statements body
    | Match (value, [constructor, fields, body]) ->
        binding (text "let " ^^ pattern constructor fields (uses body)) value :: statements body
    | List_cons (head, tail, element, collection) ->
        (* A method call too wide for its line moves under its receiver, as
           rustfmt breaks a chain, unless it is too wide there too, when its
           argument moves onto a line of its own instead. *)
        let pushed = ".push_front(" ^ element.name ^ ");" in
        [binding (text ("let " ^ element.name)) head; binding (text ("let mut " ^ collection.name)) tail;
         choose (fun ~indent ~column:_ ~margin ->
             if indent + columns (collection.name ^ pushed) <= margin then text (collection.name ^ pushed)
             else if indent + 4 + columns pushed <= margin then text collection.name ^^ nest 4 (hardline ^^ text pushed)
             else text (collection.name ^ ".push_front(") ^^ nest 4 (hardline ^^ text (element.name ^ ",")) ^^ hardline ^^
               text ");");
         text collection.name]
    | List_match (value, collection, nil, head, tail, cons) ->
        list_match (Some (text ("let mut " ^ collection.name ^ " = ") ^^ expression value ^^ text ";")) collection nil head tail cons
    | Closure closure ->
        (* Parameters too wide for the line go one per line after the bar,
           and a result type on a line of its own under them, as rustfmt
           writes them; after a sole parameter, which cannot break, the
           result type stays on its line however wide. *)
        let before_result = match closure.parameters with _ :: _ :: _ -> space | _ -> text " " in
        let head = group (text (closure_opening closure) ^^
          align (separate (text "," ^^ space) (closure_parameters closure) ^^
                 text "|" ^^ Option.fold ~none:empty ~some:(fun result -> before_result ^^ text ("-> " ^ ty result))
                   closure.result)) in
        (* A body that does not fit after the parameters goes into a block,
           as rustfmt writes it; a match is one already, and rustfmt lets a
           struct literal span lines unblocked too, but a conditional only
           on one line. *)
        let closure_text = match[@warning "-4"] closure.body, statements closure.body with
          | _, items when Option.is_some closure.result -> head ^^ text " " ^^ block items
          (* A closure returning the unit value has an empty body. *)
          | Reference "()", _ -> head ^^ text " {}"
          (* A match written with [Option]'s methods is a call, not a block. *)
          | (Match _ | Construct ({fields = Some _; tuple = false; _}, _)), [document]
            when (match closure.body with
                | Match (_, ([_; _] as branches)) -> Option.is_none (option_branches branches)
                | _ -> true) ->
              head ^^ text " " ^^ document
          | _, [document] ->
              head ^^ group (if_broken (text " {" ^^ nest 4 (hardline ^^ document) ^^ hardline ^^ text "}") (text " " ^^ document))
          | _, items -> head ^^ text " " ^^ block items in
        List.map (fun ((local : local), value) -> binding (text ("let " ^ local.name)) value) closure.initializers
        @ [closure_text]
    (* An update writes the entry in place, beyond the end writing nothing,
       and a push appends it, each to the array moved into a mutable local. *)
    | Vector (Vector_set (path, array, index, slot), [value; position; entry]) ->
        [binding (text ("let mut " ^ array.name)) value;
         text ("if let " ^ spell Value "::core::option::Option::Some" ^ "(" ^ slot.name ^ ") = ") ^^ call (spell Value path) [position] ^^
           text (".and_then(|" ^ index.name ^ "| " ^ array.name ^ ".get_mut(" ^ index.name ^ ")) {") ^^
           nest 4 (hardline ^^ text ("*" ^ slot.name ^ " = ") ^^ expression entry ^^ text ";") ^^ hardline ^^ text "}";
         text array.name]
    (* A slot read and written back is taken out of the array, left empty,
       and then overwritten. *)
    | Vector (Vector_modify (path, index, array, slot, field), [value; position; absent; entry]) ->
        let none = spell Value "::core::option::Option::None" and some = spell Value "::core::option::Option::Some" in
        [binding (text ("let mut " ^ array.name)) value;
         text "match " ^^ call (spell Value path) [position] ^^
           text (".and_then(|" ^ index.name ^ "| " ^ array.name ^ ".get_mut(" ^ index.name ^ ")) {") ^^
           nest 4 (hardline ^^ text (none ^ " => ") ^^ expression absent ^^ text "," ^^
             hardline ^^ text (some ^ "(" ^ slot.name ^ ") => {") ^^
             nest 4 (hardline ^^ text ("let " ^ field.name ^ " = " ^ spell Value "::std::mem::take" ^ "(" ^ slot.name ^ ");") ^^
               hardline ^^ text ("*" ^ slot.name ^ " = ") ^^ expression entry ^^ text ";" ^^ hardline ^^ text array.name) ^^
             hardline ^^ text "}") ^^ hardline ^^ text "}"]
    | Vector (Vector_push array, [value; entry]) ->
        [binding (text ("let mut " ^ array.name)) value;
         text (array.name ^ ".push(") ^^ expression entry ^^ text ");";
         text array.name]
    | value -> [expression value]
  (* A match on the front of a deque, after the statement that binds it. A
     tail only matched again is popped in place, and a match that only
     tests, keeps or maps the front is written with [Option]'s methods. *)
  and list_match binding (collection : local) nil (head : local) (tail : local) cons =
    let used = uses cons in
    let popped = text (collection.name ^ ".pop_front()") in
    let binding = Option.to_list binding in
    match if Locals.mem tail.id used then None else option_method popped nil head cons with
    | Some document -> binding @ [document]
    | None ->
        let none = spell Value "::core::option::Option::None" and some = spell Value "::core::option::Option::Some" in
        let head_pattern = some ^ "(" ^ (if Locals.mem head.id used then head.name else "_") ^ ")" in
        let rest = match cons with
          | Local result when result.id = tail.id && not result.boxed -> [text collection.name]
          | List_match (Local inner, inner_collection, inner_nil, inner_head, inner_tail, inner_cons)
            when inner.id = tail.id && not inner.boxed && Locals.find_opt tail.id used = Some 1 ->
              list_match (if inner_collection.name = collection.name then None
                          else Some (text ("let mut " ^ inner_collection.name ^ " = " ^ collection.name ^ ";")))
                inner_collection inner_nil inner_head inner_tail inner_cons
          | _ when Locals.mem tail.id used -> text ("let " ^ tail.name ^ " = " ^ collection.name ^ ";") :: statements cons
          | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
          | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
          | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
          | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
          | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> statements cons in
        let cons_arm = match cons with
          | Conditional _ when not (Locals.mem tail.id used) -> arm (text head_pattern) cons
          | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
          | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
          | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
          | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
          | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> arm_statements (text head_pattern) rest in
        binding @ [text "match " ^^ popped ^^ text " " ^^ block [arm (text none) nil; cons_arm]]
  (* A conditional or a block is a block arm, which takes no comma. rustfmt
     begins no operator chain spanning lines on the arrow's line. *)
  and arm pattern body = match body with
    | Conditional (condition, yes, no) -> pattern ^^ text " => " ^^ block [broken_conditional condition yes no]
    | Conjoin _ | Disjoin _ | Equal _ -> arm_statements ~extendable:false pattern (statements body)
    | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
    | Decimal_string _ | Integer_literal _ | Negate _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
    | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _
    | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> arm_statements pattern (statements body)
  and arm_statements ?(extendable = true) pattern = function
    | [document] ->
        (* rustfmt keeps a body after its arrow unless, in a block of its own,
           it takes one line, or two lines fewer, or its first line no longer
           ends by opening a call; or unless it does not fit there, or spans
           lines when it may not begin there. *)
        let same = pattern ^^ text " => " ^^ document ^^ text "," and next = pattern ^^ text " => " ^^ block [document] in
        choose (fun ~indent ~column ~margin ->
            match layout_lines ~indent ~column ~margin same with
            | [line] when columns line <= margin -> same
            | _ when not extendable -> next
            | lines ->
                let body = layout_lines ~indent:(indent + 4) ~column:(indent + 4) ~margin document in
                let opens lines = match lines with first :: _ -> String.ends_with ~suffix:"(" first | [] -> false in
                let fits lines = List.for_all (fun line -> columns line <= margin) lines in
                if not (first_line_fits ~indent ~column ~margin same) || (List.length body = 1 && fits body)
                   || List.length lines > List.length body + 1 || (opens lines && not (opens body)) then next
                else same)
    | items -> pattern ^^ text " => " ^^ block items
  and flat_conditional condition yes no =
    text "if " ^^ expression condition ^^ text " { " ^^ expression yes ^^ text " } else " ^^
      (match[@warning "-4"] no with
       | Conditional (condition, yes, no) -> flat_conditional condition yes no
       | _ -> text "{ " ^^ expression no ^^ text " }")
  and broken_conditional condition yes no =
    if_header condition ^^ block (statements yes) ^^ text " else " ^^
      (match[@warning "-4"] no with
       | Conditional (condition, yes, no) -> broken_conditional condition yes no
       | _ -> block (statements no))
  (* [if] and its condition, then the space or line break before its block:
     rustfmt opens the block on a line of its own after a condition spanning
     lines, unless the condition's last line only closes brackets, indented
     no further than the [if], and after one that fits on its line only
     without the brace. A [match] and its scrutinee are laid out alike. *)
  and if_header condition = control_header "if" condition
  and match_header scrutinee = control_header "match" scrutinee
  and control_header keyword value =
    let header = text (keyword ^ " ") ^^ expression value in
    choose (fun ~indent ~column ~margin ->
        match List.rev (layout_lines ~indent ~column ~margin header) with
        | [] -> header ^^ text " "
        | [line] -> if columns line + 2 <= margin then header ^^ text " " else header ^^ hardline
        | last :: _ ->
            let content = String.trim last in
            let leading = String.length last - String.length content in
            let closing = String.for_all (fun character -> String.contains "()]}?>" character) content in
            if closing && leading <= indent then header ^^ text " " else header ^^ hardline)
  (* The statements of a definition run as a loop: set-up, the loop, and
     the finish that extends the accumulated front or resumes the saved
     frames. Each statement records whether a block ends it with a
     semicolon. *)
  and loop_statements (recursion : recursion_loop) =
    let none = spell Value "::core::option::Option::None" and some = spell Value "::core::option::Option::Some" in
    let statement document = document, true and compound document = document, false in
    let terminated = List.map (fun (document, semicolon) -> if semicolon then document ^^ text ";" else document) in
    let braced = function [] -> text "{}" | items -> block (terminated items) in
    (* A final list is appended element by element as far as it is built
       by constructors. *)
    let rec appended accumulator = function
      | List_empty -> []
      | List_cons (head, rest, _, _) -> statement (call (accumulator ^ ".push_back") [head]) :: appended accumulator rest
      | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
        | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
        | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_match _ | Project _
        | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _
        | Match _ | Vector _) as value -> [statement (call (accumulator ^ ".extend") [value])] in
    let exit value = match[@warning "-4"] recursion.shape, recursion.frames, recursion.accumulator with
      | Forever _, Some _, _ -> [statement (text "break " ^^ expression value)]
      | _, _, Some accumulator -> appended accumulator value @ [statement (text ("return " ^ accumulator))]
      | _ -> [statement (text "return " ^^ expression value)] in
    let stack = Option.fold ~none:"" ~some:(fun (stack, _, _) -> stack) recursion.frames in
    (* A borrowed deque is walked by its iterator, whose next entry is its
       front. *)
    let front (list : local) =
      list.name ^ (if List.exists (fun (other : local) -> other.id = list.id) recursion.iterated
                   then ".next()" else ".pop_front()") in
    (* Whether leaving the loop returns its value as it is. *)
    let returned = match[@warning "-4"] recursion.shape, recursion.frames, recursion.accumulator with
      | Forever _, Some _, _ | _, _, Some _ -> false
      | _ -> true in
    (* The arms of a match on an option: what absence does, and the pattern
       and what presence does. *)
    let optional = function
      | [({option = Some false; _}, [], absent); (({option = Some true; _} as present), fields, body)]
      | [(({option = Some true; _} as present), fields, body); ({option = Some false; _}, [], absent)] ->
          Some (absent, present, fields, body)
      | _ -> None in
    (* A guard reads its pattern's bindings through references, so it may
       only borrow them. *)
    let rec borrowing (fields : local list) value =
      let bound (local : local) = List.exists (fun (field : local) -> field.id = local.id) fields in
      match value with
      | Local local | Callback local | Owned_callback local -> not (bound local)
      | Invoke (local, arguments) -> not (bound local) && List.for_all (borrowing fields) arguments
      | Borrow (Local _) -> true
      | Let _ | Closure _ -> false
      | (Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
        | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
        | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _
        | Invoke_value _ | Box _ | Shared_callable _ | Match _ | Vector _) as value -> List.for_all (borrowing fields) (children value) in
    let rec go = function[@warning "-4"]
      | Exit value -> exit value
      | Next [] -> []
      (* A deque given back its front is pushed onto in place. *)
      | Next [((local : local), List_cons (head, Local tail, _, _))] when tail.id = local.id && not tail.boxed ->
          [statement (call (local.name ^ ".push_front") [head])]
      | Next [((local : local), value)] -> [compound (assigned (text local.name) (trailed value))]
      | Next updates ->
          [compound (assigned (text ("(" ^ String.concat ", " (List.map (fun ((local : local), _) -> local.name) updates) ^ ")"))
             (listed "(" ")" 60 (List.map snd updates)))]
      | Then (Push_back value, rest) -> statement (call (Internal_error.expected "recursion.accumulator" recursion.accumulator ^ ".push_back") [value]) :: go rest
      | Then (Push_frame [], rest) -> statement (text (stack ^ " += 1")) :: go rest
      | Then (Push_frame values, rest) ->
          let values = List.mapi (fun position value ->
              if List.exists (fun (at, _, _) -> at = position) recursion.boxed
              then Call ("::std::boxed::Box::new", [value]) else value) values in
          (* A frame of several values is a tuple, the push's sole
             argument, which overflows it as rustfmt lets it. *)
          (match values with
           | [value] -> statement (call (stack ^ ".push") [value])
           | _ ->
               let tuple = listed "(" ")" 60 values in
               let opened = choose (fun ~indent:_ ~column ~margin -> match flat_width tuple with
                   | Some width when width <= 60 && column + width + 2 <= margin -> tuple
                   | _ -> listed "(" ")" (-1) values) in
               statement (text (stack ^ ".push(") ^^ opened ^^ text ")")) :: go rest
      | Bind (local, value, rest) -> compound (binding (text ("let " ^ local.name)) value) :: go rest
      | Branch (value, [constructor, fields, rest]) ->
          statement (text "let " ^^ pattern constructor fields (loop_uses rest) ^^ text " = " ^^ expression value) :: go rest
      | Branch (value, branches) ->
          (match optional branches with
           (* An absent option that leaves the loop, returned as it is, is
              passed on by [?], as Clippy asks. *)
           | Some (Exit (Construct ({option = Some false; _}, [])), _, fields, rest) when returned ->
               let unwrapped = receiver value ^^ text "?" in
               (match fields with
                | [(field : local)] when Locals.mem field.id (loop_uses rest) ->
                    compound (assigned (text ("let " ^ field.name)) unwrapped)
                | _ -> statement unwrapped) :: go rest
           (* A present option tested by a condition whose failure does what
              absence does is tested by the arm's guard, as Clippy asks, and
              a wildcard arm does what both do. *)
           | Some (absent, present, fields, If (condition, yes, no)) when no = absent && borrowing fields condition ->
               let used = add (uses condition) (loop_uses yes) in
               [compound (match_header value ^^
                  block [loop_arm (pattern present fields used ^^ text " if " ^^ expression condition) yes;
                         loop_arm (text "_") absent])]
           | _ ->
               [compound (match_header value ^^
                  block (List.map (fun (constructor, fields, body) -> loop_arm (pattern constructor fields (loop_uses body)) body)
                           branches))])
      | If (Let (local, value, condition), yes, no) ->
          (match go (If (condition, yes, no)) with
           | [] -> []
           | rest -> compound (binding (text ("let " ^ local.name)) value) :: rest)
      | If (condition, yes, no) ->
          (match go yes, go no with
           | [], [] -> []
           | yes, [] -> [compound (if_header condition ^^ braced yes)]
           | [], no -> [compound (if_header (Negate condition) ^^ braced no)]
           (* An alternative that is itself a test continues the chain, as
              Clippy asks. *)
           | yes, [(chained, false)]
             when (match[@warning "-4"] no with If (Let _, _, _) -> false | If _ -> true | _ -> false) ->
               [compound (if_header condition ^^ braced yes ^^ text " else " ^^ chained)]
           | yes, no -> [compound (if_header condition ^^ braced yes ^^ text " else " ^^ braced no)])
      | Pop (list, head, nil, cons) ->
          let head_pattern = some ^ "(" ^ (if Locals.mem head.id (loop_uses cons) then head.name else "_") ^ ")" in
          [compound (text ("match " ^ front list ^ " ") ^^ block [loop_arm (text none) nil; loop_arm (text head_pattern) cons])]
    (* An arm whose one statement fits on its line stays after the arrow; a
       match on its own is the arm's body, as rustfmt writes it. *)
    and loop_arm pattern body = match[@warning "-4"] body, go body with
      | _, [] -> pattern ^^ text " => {}"
      | _, [document, true] ->
          let same = pattern ^^ text " => " ^^ document ^^ text "," and next = pattern ^^ text " => " ^^ braced [document, true] in
          choose (fun ~indent ~column ~margin ->
              match layout_lines ~indent ~column ~margin same with
              | [line] when columns line <= margin -> same
              | _ -> next)
      | (Branch (_, _ :: _ :: _) | Pop _), [document, false] -> pattern ^^ text " => " ^^ document ^^ text ","
      | _, items -> pattern ^^ text " => " ^^ braced items in
    let result = recursion.result.name in
    (* A borrowed deque that only a [While] loop's header walks, neither its
       body nor its finish reading or assigning it, is walked by a [for]
       loop, as Clippy asks, with no iterator of its own. *)
    let rec assigns (list : local) = function
      | Exit _ -> false
      | Next updates -> List.exists (fun ((local : local), _) -> local.id = list.id) updates
      | Then (_, rest) | Bind (_, _, rest) -> assigns list rest
      | Branch (_, branches) -> List.exists (fun (_, _, body) -> assigns list body) branches
      | If (_, yes, no) | Pop (_, _, yes, no) -> assigns list yes || assigns list no in
    let walking = match recursion.shape with
      | While (list, _, cons, final)
        when List.exists (fun (other : local) -> other.id = list.id) recursion.iterated
             && not (Locals.mem list.id (loop_uses cons)) && not (assigns list cons)
             && not (Locals.mem list.id (uses final)) -> Some list.id
      | While _ | Forever _ -> None in
    let setup = Option.fold ~none:[] ~some:(fun accumulator ->
        [text ("let mut " ^ accumulator ^ " = ") ^^ expression List_empty ^^ text ";"]) recursion.accumulator @
      List.filter_map (fun (list : local) ->
          if walking = Some list.id then None else Some (text ("let mut " ^ list.name ^ " = " ^ list.name ^ ".iter();")))
        recursion.iterated @
      (match recursion.frames with
       | Some (stack, [], _) -> [text ("let mut " ^ stack ^ " = 0usize;")]
       | Some (stack, binders, _) ->
           (* A stack holding boxed closures names their trait, leaving the
              rest of its element type to inference. *)
           let annotation = match recursion.boxed with
             | [] -> ""
             | boxed ->
                 let slot position = match List.find_opt (fun (at, _, _) -> at = position) boxed with
                   | Some (_, arity, repeatable) ->
                       spell Type "::std::boxed::Box" ^ "<dyn "
                       ^ spell Type (if repeatable then "::std::ops::Fn" else "::std::ops::FnOnce")
                       ^ "(" ^ String.concat ", " (List.init arity (fun _ -> "_")) ^ ") -> _>"
                   | None -> "_" in
                 let slots = List.mapi (fun position _ -> slot position) binders in
                 ": " ^ spell Type "::std::vec::Vec" ^ "<"
                 ^ (match slots with [one] -> one | _ -> "(" ^ String.concat ", " slots ^ ")") ^ ">" in
           [text ("let mut " ^ stack ^ annotation ^ " = " ^ spell Value "::std::vec::Vec::new" ^ "();")]
       | None -> []) in
    let resume = match recursion.frames with
      | None -> []
      | Some (stack, binders, value) ->
          let assignment = text (result ^ " = ") ^^ expression value ^^ text ";" in
          let names = String.concat ", " (List.map (fun (binder : local) -> binder.name) binders) in
          [(match binders with
            | [] -> text ("for _ in 0.." ^ stack ^ " ") ^^ block [assignment]
            | [_] -> text ("while let " ^ some ^ "(" ^ names ^ ") = " ^ stack ^ ".pop() ") ^^ block [assignment]
            | _ -> text ("while let " ^ some ^ "((" ^ names ^ ")) = " ^ stack ^ ".pop() ") ^^ block [assignment]);
           text result] in
    match recursion.shape with
    | While (list, head, cons, final) ->
        let header =
          if walking = Some list.id then
            text ("for " ^ (if Locals.mem head.id (loop_uses cons) then head.name else "_") ^ " in " ^ list.name ^ " ")
          else if Locals.mem head.id (loop_uses cons)
          then text ("while let " ^ some ^ "(" ^ head.name ^ ") = " ^ front list ^ " ")
          else text ("while " ^ front list ^ ".is_some() ") in
        let finish = match recursion.frames, recursion.accumulator with
          | Some _, _ -> (text ("let mut " ^ result ^ " = ") ^^ expression final ^^ text ";") :: resume
          | None, Some accumulator -> terminated (appended accumulator final) @ [text accumulator]
          | None, None -> statements final in
        setup @ [header ^^ braced (go cons)] @ finish
    | Forever body ->
        let loop = text "loop " ^^ braced (go body) in
        (match recursion.frames with
         | Some _ -> setup @ [text ("let mut " ^ result ^ " = ") ^^ loop ^^ text ";"] @ resume
         | None -> setup @ [loop])
  (* A sole argument that is itself delimited, a conditional, or a borrow
     of a call or of a block overflows its call, as rustfmt lets it, when
     the first line still fits; otherwise it moves onto a line of its own. One wider than a call's 60 columns of arguments, or
     too wide for the rest of the line, overflows broken, so a call that must
     break always does. *)
  and call ?broken ?trailing ?limit head arguments = called ?broken ?trailing ?limit (text head) arguments
  (* A call of a computed callee, such as a call's result, lays out its
     arguments as a named function's, keeping the callee on one line when it
     fits there, as rustfmt does. A call overflowing its enclosing call's
     sole argument is followed by that call's closing brackets, the
     [trailing] columns its last line needs, and is laid out within the
     [limit] columns from its start that rustfmt gives it. *)
  (* A clone or a codata observation: its receiver and the fields and
     clones that follow it, laid out as rustfmt lays out a chain. On one
     line when it fits there, within 60 columns when it has more than one
     suffix, and otherwise with each suffix on a line of its own: indented
     under a receiver on one line, and level with the start of a receiver
     broken over lines, which ends in its closing bracket. A receiver no
     wider than an indentation takes the suffixes after it on its line. *)
  and suffixed value =
    let rec parts value = match[@warning "-4"] value with
      | Clone inner -> let base, suffixes = parts inner in base, suffixes @ [".clone()"]
      | Observation (inner, field, cloned) ->
          let base, suffixes = parts inner in
          base, suffixes @ (("." ^ field) :: if cloned then [".clone()"] else [])
      | value -> receiver value, [] in
    let base, suffixes = parts value in
    let together = base ^^ concat (List.map text suffixes) in
    let rec absorbed base = function
      | suffix :: rest when Option.fold ~none:false ~some:(fun width -> width <= 4) (flat_width base) ->
          absorbed (base ^^ text suffix) rest
      | rest -> base, rest in
    choose (fun ~indent ~column ~margin ->
        let limit = match suffixes with [_] -> margin | _ -> min margin (column + 60) in
        match layout_lines ~indent ~column ~margin together with
        | [line] when columns line <= limit -> together
        | _ ->
            let base, suffixes = absorbed base suffixes in
            let below = concat (List.map (fun suffix -> hardline ^^ text suffix) suffixes) in
            match layout_lines ~indent ~column ~margin base with
            | [_] -> base ^^ nest 4 below
            | _ -> base ^^ below)
  (* A closure's capture keyword and opening bar, and its parameters, each
     with its type: a parameter the body never reads is marked unused by a
     leading underscore, as a function's is. *)
  and closure_opening closure = (if List.is_empty closure.captures then "" else "move ") ^ "|"
  and closure_parameters closure =
    let used = uses closure.body in
    let parameter (local : local) =
      if Locals.mem local.id used || String.starts_with ~prefix:"_" local.name then local.name else "_" ^ local.name in
    List.map (fun ((local : local), kind) -> text (parameter local ^ ": " ^ ty kind)) closure.parameters
  and called ?(broken = false) ?(trailing = 0) ?limit head arguments =
    let head = match flat_width head with
      | Some width -> let flat = text (Pretty.render ~width:max_int head) in
          choose (fun ~indent:_ ~column ~margin -> if column + width <= margin then flat else head)
      | None -> head in
    match[@warning "-4"] arguments with
    | [] -> head ^^ text "()"
    | [(Call _ | Invoke _ | Invoke_value _ | Box _ | Construct (_, _ :: _) | Convert _ | Closure _ | Match _
       | Let _ | List_cons _ | List_match _ | Shared_callable _ | Conditional _
       | Borrow (Call _ | Invoke _ | Invoke_value _ | Box _ | Construct (_, _ :: _) | Convert _ | Closure _
                | Let _ | List_cons _ | List_match _ | Match _))
       as argument] ->
        let document = expression argument in
        let broken = broken || not (Option.fold ~none:false ~some:(fun width -> width <= 60) (flat_width document)) in
        (* rustfmt lays out a call overflowing a call within the call's 60
           columns of arguments, and keeps it on the line of the callee only
           when its first line ends within the call's own width, which
           counts every closing bracket that would follow it on one line. *)
        let nested = match argument with
          | Call _ | Invoke _ | Invoke_value _ | Box _ | Convert _ | Shared_callable _
          | Construct ({fields = None; tuple = false; _}, _)
          | Borrow (Call _ | Invoke _ | Invoke_value _ | Box _ | Convert _ | Construct ({fields = None; tuple = false; _}, _)) ->
              true
          | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
          | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
          | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
          | Project _ | Observation _ | Closure _ | Let _ | Match _ | Vector _ -> false in
        (* A call of one argument as the sole argument spans lines only as
           the overflow, which leaves room for the brackets after it. *)
        let sole = nested && match argument with
          | Call (_, [_]) | Invoke (_, [_]) | Invoke_value (_, [_]) | Construct (_, [_]) | Box _ | Convert _ | Shared_callable _
          | Borrow (Call (_, [_]) | Invoke (_, [_]) | Invoke_value (_, [_]) | Construct (_, [_]) | Box _ | Convert _) -> true
          | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
          | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
          | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
          | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Closure _ | Let _ | Match _
          | Vector _ -> false in
        let limit_within = match limit, flat_width head with
          | Some limit, Some width -> Some (min 60 (limit - width - 2))
          | _ -> Some 60 in
        let opened = overflowed ~broken:(not broken) ~trailing:(trailing + 1) ?limit:(if nested then limit_within else None)
            argument in
        let overflow = head ^^ text "(" ^^ opened ^^ text ")" and vertical = head ^^ delimited "(" ")" (-1) [trailed argument] in
        let flat = if broken then None else Some (head ^^ text "(" ^^ document ^^ text ")") in
        (* A closure overflows broken over lines only when its first line, with room
           for the closing parenthesis, is within the call's 60 columns of
           arguments and the rest of the line, or when it cannot fit on a
           line of its own either. *)
        (* The column at which the call's own width ends. *)
        let bound ~column ~margin = match limit with
          | Some limit -> min (column + limit) (margin - trailing)
          | None -> margin - trailing in
        (* rustfmt overflows a sole closure whose body is a conditional short
           enough for one line only on one line: broken, it goes on a line
           of its own. *)
        let conditional = function[@warning "-4"]
          | Closure {body = Conditional (condition, yes, no); _}
          | Borrow (Closure {body = Conditional (condition, yes, no); _}) ->
              Option.fold ~none:false ~some:(fun width -> width <= 50) (flat_width (flat_conditional condition yes no))
          | _ -> false in
        let closure_fits ~indent ~column ~margin = match[@warning "-4"] argument, flat_width head with
          (* A closure that captures clones is a block, which overflows. *)
          | (Closure {initializers = _ :: _; _} | Borrow (Closure {initializers = _ :: _; _})), _ -> true
          | (Closure closure | Borrow (Closure closure)), Some width ->
              let start = column + width + 1 in
              let width_left = bound ~column ~margin - start - 1 in
              let room = min 60 width_left in
              (* rustfmt lays the parameters out on one line only within
                 the rest of the line less the four columns of [|| {], which
                 it reserves whatever the body. *)
              let parameters = text (closure_opening closure) ^^ separate (text ", ") (closure_parameters closure)
                               ^^ text "|" in
              (* Its closing brackets count on its last line, as they do when
                 it is printed. *)
              (match layout_lines ~indent ~column:start ~margin (opened ^^ text (String.make (trailing + 1) ')')) with
               (* Its parameters stay on its first line, or the call is
                  vertical. That line is at most 60 columns wide, and
                  leaves the closing parenthesis room within the bound. *)
               | first :: _ :: _ ->
                   columns first - start <= room
                   && Option.fold ~none:false ~some:(fun width -> width + 3 <= width_left) (flat_width parameters)
                   && List.length (String.split_on_char '|' first) > 2
                   && not (conditional argument)
               | _ -> true) ||
              (not (conditional argument)
               && List.exists (fun line -> columns line > margin) (layout_lines ~indent ~column ~margin vertical))
          (* rustfmt overflows a conditional or a match only when its
             condition or scrutinee stays on the first line. *)
          | (Conditional _ | Match _ | Borrow (Match _)), Some width ->
              (match layout_lines ~indent ~column:(column + width + 1) ~margin opened with
               | first :: _ -> String.ends_with ~suffix:"{" first
               | [] -> true)
          | _ -> true in
        choose (fun ~indent ~column ~margin ->
            let bound = bound ~column ~margin in
            let within ?(spanning = true) document = match layout_lines ~indent ~column ~margin document with
              | [line] -> columns line <= bound
              | first :: _ -> spanning && columns first <= if nested then bound - 1 else margin
              | [] -> true in
            match flat with
            | Some flat when within ~spanning:(not sole) flat -> flat
            | _ when within overflow && closure_fits ~indent ~column ~margin -> overflow
            | _ -> vertical)
    | _ -> head ^^ listed "(" ")" (if broken then -1 else 60) arguments
  (* Arguments or tuple fields, the last overflowing the list when it is a
     block, a closure or a match and the others fit before it on one line,
     as rustfmt lays them out. *)
  and listed opening closing limit values =
    let items = List.map trailed values in
    let plain = mixed opening closing items (delimited opening closing limit items) in
    match[@warning "-4"] List.rev values, List.rev items with
    | (Let _ | List_cons _ | List_match _ | Closure _ | Match _) :: _ :: _, last :: earlier ->
        let earlier = separate (text ", ") (List.rev earlier) in
        (match flat_width earlier with
         | Some width when width <= 60 ->
             (* The others stay on the first line unbroken, or the list is vertical. *)
             let earlier = text (Pretty.render ~width:max_int earlier) in
             let overflow = text opening ^^ earlier ^^ text ", " ^^ last ^^ text closing in
             (* Overflowed over lines, the arguments' first line, with room
                for the closing bracket, is within the call's 60 columns. *)
             let within ~indent ~column ~margin = match layout_lines ~indent ~column ~margin overflow with
               | first :: _ :: _ -> let start = column + 1 in columns first - start + 1 <= min 60 (margin - start - 2)
               | _ -> true in
             choose (fun ~indent ~column ~margin ->
                 if first_line_fits ~indent ~column ~margin overflow && within ~indent ~column ~margin then overflow
                 else plain)
         | _ -> plain)
    | _ -> plain
  (* rustfmt packs a list it would otherwise break one item per line as
     many to a line as fit, each followed by its comma, when every item is
     simple and at most 10 columns wide: a literal or a name, possibly
     borrowed, negated or dereferenced, or a field of one. *)
  and mixed opening closing items vertical =
    let simple item = match flat_width item with
      | Some width when width <= 10 ->
          let spelt = Pretty.render ~width:max_int item in
          let rec unprefixed index =
            if index < String.length spelt && String.contains "&*!-" spelt.[index] then unprefixed (index + 1) else index in
          let start = unprefixed 0 in
          let word = String.sub spelt start (String.length spelt - start) in
          let part character = character = '_' || character = '.'
                               || (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z')
                               || (character >= '0' && character <= '9') in
          word <> "" && word.[0] <> '.' && String.for_all part word
      | _ -> false in
    if items = [] || not (List.for_all simple items) then vertical
    else
      let packed = text opening ^^ nest 4 (hardline ^^ fill (List.map (fun item -> item ^^ text ",") items))
                   ^^ hardline ^^ text closing in
      choose (fun ~indent ~column ~margin ->
          match layout_lines ~indent ~column ~margin vertical with
          | [_] -> vertical
          | _ -> packed)
  (* A closure shared as an [Rc] opens its body after [Rc::new(]; a named
     callable fits within the call like any other argument. *)
  and shared ?(broken = false) ?trailing ?limit value =
    call ~broken:(broken || match value with Closure _ -> true | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Let _ | Match _ | Vector _ -> false) ?trailing ?limit
      (spell Value "::std::rc::Rc::new") [value]
  (* A sole call argument laid out with its own arguments broken; a
     borrowed one overflows as what it borrows does. *)
  and overflowed ?broken ?trailing ?limit value = match value with
    | Borrow ((Local _ | Project _) as borrowed) -> text "&" ^^ in_place borrowed
    | Borrow borrowed -> text "&" ^^ overflowed ?broken ?trailing ?limit:(Option.map (fun limit -> limit - 1) limit) borrowed
    | Call (name, arguments) -> call ~broken:true ?trailing ?limit (spell Value name) arguments
    | Invoke (local, arguments) -> call ~broken:true ?trailing ?limit local.name arguments
    | Invoke_value ((Call _ | Invoke _ | Invoke_value _ | Reference _ | Local {boxed = false; _}) as value, arguments) ->
        called ~broken:true ?trailing ?limit (expression value) arguments
    | Convert (path, _, value) -> call ~broken:true ?trailing ?limit (spell Value path) [value]
    | Shared_callable value -> shared ?broken ?trailing ?limit value
    | Box (Local local | Clone (Local local)) when local.boxed -> expression value
    | Box value -> call ~broken:true ?trailing ?limit (spell Value (link_item "Link::new")) [value]
    | Construct ({path; fields = None; tuple = false; _}, (_ :: _ as arguments)) ->
        call ~broken:true ?trailing ?limit (spell Value path) arguments
    | Local _ | Callback _ | Owned_callback _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
    | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Normalize_unsigned _
    | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _
    | Invoke_value _ | Closure _ | Let _ | Match _ | Vector _ -> expression value
  (* A value that one more column follows on its last line, a comma, a
     semicolon or a closing bracket: a call there leaves room for it, as
     rustfmt lays out a list's item, or a local's value, within one column
     less, though not the lists and blocks within it. *)
  and trailed value = match Printed.find_opt trailed_printed value with
    | Some document -> document
    | None -> let document = printed_trailed value in Printed.replace trailed_printed value document; document
  and printed_trailed value = match value with
    | Borrow ((Local _ | Project _) as borrowed) -> text "&" ^^ in_place borrowed
    | Borrow borrowed -> text "&" ^^ trailed borrowed
    | Call (name, arguments) -> call ~trailing:1 (spell Value name) arguments
    | Invoke (local, arguments) -> call ~trailing:1 local.name arguments
    | Invoke_value ((Call _ | Invoke _ | Invoke_value _ | Reference _ | Local {boxed = false; _}) as value, arguments) ->
        called ~trailing:1 (expression value) arguments
    | Convert (path, _, value) -> call ~trailing:1 (spell Value path) [value]
    | Box (Local local | Clone (Local local)) when local.boxed -> expression value
    | Box value -> call ~trailing:1 (spell Value (link_item "Link::new")) [value]
    | Shared_callable value -> shared ~trailing:1 value
    | Construct ({path; fields = None; tuple = false; phantom = None; _}, (_ :: _ as arguments)) ->
        call ~trailing:1 (spell Value path) arguments
    | Local _ | Callback _ | Owned_callback _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
    | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Normalize_unsigned _
    | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _
    | Invoke_value _ | Closure _ | Let _ | Match _ | Vector _ -> expression value
  and receiver value = match[@warning "-4"] value with
    | Local local when local.boxed -> text ("(*" ^ local.name ^ ")")
    | Local _ | Reference _ | Call _ | Invoke _ | Invoke_value _ | Clone _ | Box _ | Shared_callable _ | Construct _
    | Observation _ | Vector ((Vector_get _ | Vector_length _ | Vector_make _ | Vector_fold _ | Vector_scan _), _) ->
        expression value
    | Project (_, _, local) when not local.boxed -> in_place value
    | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Boolean _ | Decimal_string _
    | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
    | Normalize_unsigned _ | Word _ | List_cons _ | List_empty | List_match _ | Project _ | Closure _ | Let _
    | Match _ | Vector _ -> text "(" ^^ in_place value ^^ text ")"
  (* A value read in place, borrowed or a method's receiver: a link, or a
     field holding one, is read through its [Deref] rather than given up. *)
  and in_place value = match[@warning "-4"] value with
    | Local local when local.boxed -> text ("*" ^ local.name)
    | Project (value, field, local) ->
        let base = match value with
          | Local local when local.boxed -> text local.name
          | Local _ | Reference _ | Call _ | Invoke _ | Invoke_value _ | Project _ | Clone _ | Box _ -> in_place value
          | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Boolean _ | Decimal_string _
          | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
          | Normalize_unsigned _ | Word _ | Construct _ | List_cons _ | List_empty | List_match _
          | Observation _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> text "(" ^^ expression value ^^ text ")" in
        (if local.boxed then text "*" else empty) ^^ base ^^ text ("." ^ field)
    | _ -> expression value
  (* The precedence of a word operand on [Rust_word]'s scale. *)
  and ranked value = match value with
    | Word (value, operands) -> Rust_word.render_ranked ~operands:(List.map ranked operands) value
    | Local _ | Callback _ | Owned_callback _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Convert _ | Clone _ | Box _
    | Call _ | Invoke _ | Invoke_value _ | Shared_callable _ | Construct _ | Observation _ -> 100, flat value
    | Normalize_unsigned _ -> 40, flat value
    | Project _ -> 100, flat value
    | Borrow _ | Dereference _ | Negate _ -> 90, flat value
    | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Closure _ | Let _ | Match _ | List_cons _ | List_match _
    | Vector ((Vector_set _ | Vector_push _ | Vector_modify _), _) -> 0, flat value
    | List_empty | Vector ((Vector_get _ | Vector_length _ | Vector_make _ | Vector_fold _ | Vector_scan _), _) ->
        100, flat value
  and flat value = Pretty.render ~width:max_int (expression value)
  and boolean_operand minimum value =
    let precedence = match value with
      | Negate _ -> 80 | Equal _ -> 40 | Conjoin _ -> 30 | Disjoin _ -> 20
      | Conditional _ | Match _ | Closure _ -> 0 | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Let _ | Vector _ -> 100 in
    let document = expression value in
    if precedence < minimum then text "(" ^^ document ^^ text ")" else document
  (* Operands joined by one binary operator, laid out as rustfmt lays out
     such a chain: on one line when it fits there, or when only a final
     block spans lines, and otherwise with each operand after the first on a
     line of its own, a block deeper, led by its operator; but an operand
     follows its operator on the line before when that line, up to there, is
     no wider than that deeper indentation and the operand then fits, so as
     not to leave a short line such as the closing brackets of a call. *)
  and binary operator level operands =
    match List.map (boolean_operand level) operands with
    | [] -> empty
    | first :: rest ->
        let same = List.fold_left (fun chain operand -> chain ^^ text (" " ^ operator ^ " ") ^^ operand) first rest in
        choose (fun ~indent ~column ~margin ->
            let lines document = layout_lines ~indent ~column ~margin document in
            let block = match List.rev rest with
              | last :: earlier -> List.for_all (fun operand -> Option.is_some (flat_width operand)) (first :: earlier) &&
                                   String.starts_with ~prefix:"{" (Pretty.render ~width:max_int last)
              | [] -> false in
            match lines same with
            | [line] when columns line <= margin -> same
            | line :: _ when block && columns line <= margin -> same
            | _ ->
                List.fold_left (fun chain operand ->
                    let before = lines chain in
                    let last = Internal_error.nth before (List.length before - 1) in
                    let snuggled = chain ^^ text (" " ^ operator ^ " ") ^^ operand in
                    let after = List.filteri (fun index _ -> index >= List.length before - 1) (lines snuggled) in
                    if columns last <= indent + 4 && List.for_all (fun line -> columns line <= margin) after then snuggled
                    else chain ^^ nest 4 (hardline ^^ text (operator ^ " ") ^^ operand)) first rest)
  (* A local definition, with rustfmt's choice for its value: on the line of
     the binding when it fits there whole, and otherwise on a line of its own
     when it fits there whole, saves more than one line there, or does not
     then end its first line with an opening bracket. *)
  and binding header value = assigned header (trailed value)
  (* An assignment of a value laid out as a local definition's. *)
  and assigned header value =
    let same = header ^^ text " = " ^^ value ^^ text ";" in
    let next = header ^^ text " =" ^^ nest 4 (hardline ^^ value ^^ text ";") in
    (* A pattern broken over lines leaves the choice to the value's lines:
       those from the pattern's last line on. *)
    choose (fun ~indent ~column ~margin ->
        let fits = List.for_all (fun line -> columns line <= margin) in
        let opens bracket = function first :: _ -> String.ends_with ~suffix:bracket first | [] -> false in
        let pattern = List.length (layout_lines ~indent ~column ~margin header) in
        let rec drop count lines = match lines with
          | _ :: rest when count > 0 -> drop (count - 1) rest
          | lines -> lines in
        match drop (pattern - 1) (layout_lines ~indent ~column ~margin same) with
        | [_] as lines when fits lines -> same
        | same_lines ->
            (* rustfmt keeps a value off the line of its binding only when
               the value's first line leaves room for the semicolon. *)
            match drop (pattern - 1) (layout_lines ~indent ~column ~margin next) with
            | _ :: (first :: rest as next_lines) when (rest = [] || columns first < margin) && fits next_lines &&
                (not (fits same_lines) || List.length next_lines = 1 ||
                 List.length same_lines > List.length next_lines + 1 ||
                 List.exists (fun bracket -> opens bracket same_lines && not (opens bracket next_lines)) ["("; "{"; "["]) ->
                next
            | _ -> same) in
  let documentation document = match document with None -> empty | Some document ->
    let rendering = Doc_ir.markdown ~target_language:"rust" ~linker document in
    notices := List.rev_append rendering.notices !notices;
    lines (Doc_ir.rust_attachment rendering) ^^ hardline in
  let declaration (datatype : datatype) =
    (* A type presented natively or as a struct keeps its source constructors'
       comments in its own doc block. *)
    let sections = List.filter_map (fun (name, _, document) -> Option.map (fun document -> name, document) document)
        datatype.constructors in
    (* The [Debug] and comparison derive macros are in every prelude, and no
       type or value a unit declares can shadow a macro. An enumeration
       whose admitted equality test the program runs derives the equality
       that test becomes. *)
    let header = text ("#[derive(" ^ String.concat ", " (spell Type "::std::clone::Clone" ::
      (if datatype.copy then [spell Type "::std::marker::Copy"] else []) @ (if datatype.debug then ["Debug"] else []) @
      (if datatype.ordered then ["PartialEq"; "Eq"; "PartialOrd"; "Ord"] else if datatype.equated then ["PartialEq"; "Eq"] else []))
      ^ ")]") ^^ hardline ^^
      text (visibility datatype.destination.visibility) in
    let members items = text " {" ^^ nest 4 (hardline ^^ separate hardline items) ^^ hardline ^^ text "}" in
    match datatype.lazy_layer with
    | Some (layer, cell) ->
        (* A codata value is a shared cell computing its layer once, when it
           is first observed; dereferencing it forces the layer. The cell
           type is named, keeping the value's own declaration simple. *)
        let self = datatype.name ^ generics datatype.parameters and layer = ty layer in
        let block header items = text (header ^ " {") ^^ nest 4 (hardline ^^ separate hardline items) ^^ hardline ^^ text "}" in
        text ("/// The shared cell computing a `" ^ datatype.name ^ "` layer when it is first observed.") ^^ hardline ^^
        group (text (visibility datatype.destination.visibility ^ "type " ^ cell ^ generics datatype.parameters ^ " =") ^^
          nest 4 (space ^^ text (spell Type "::std::rc::Rc" ^ "<" ^ spell Type "::std::cell::LazyCell" ^ "<" ^ layer ^ ", " ^
            spell Type "::std::boxed::Box" ^ "<dyn " ^ spell Type "::std::ops::FnOnce" ^ "() -> " ^ layer ^ ">>>;"))) ^^
        hardline ^^ hardline ^^
        documentation datatype.documentation ^^ header ^^
        text ("struct " ^ self ^ "(" ^ cell ^ generics datatype.parameters ^ ");") ^^
        hardline ^^ hardline ^^
        block ("impl" ^ generics datatype.parameters ^ " " ^ self)
          [text "/// The value whose layer `layer` computes when it is first observed.";
           block ("pub fn new(layer: impl " ^ spell Type "::std::ops::FnOnce" ^ "() -> " ^ layer ^ " + 'static) -> Self")
             [text (datatype.name ^ "(" ^ spell Value "::std::rc::Rc::new" ^ "(" ^ spell Value "::std::cell::LazyCell::new" ^ "(" ^
                    spell Value "::std::boxed::Box::new" ^ "(layer))))")]] ^^
        hardline ^^ hardline ^^
        block ("impl" ^ generics datatype.parameters ^ " " ^ spell Type "::std::ops::Deref" ^ " for " ^ self)
          [text ("type Target = " ^ layer ^ ";");
           empty;
           block ("fn deref(&self) -> &" ^ layer) [text "&self.0"]]
    | None ->
    match datatype.alias with
    | Some alias ->
      let native = match alias with
        | Vec_alias ->
          (match[@warning "-4"] datatype.constructors with
           | [_, [Named (_, [element])], _] -> spell Type "::std::vec::Vec" ^ "<" ^ ty element ^ ">"
           | _ -> Internal_error.violated "a vector alias has one constructor of one vector field")
        | Deque_alias ->
          (match List.find_opt (fun (_, fields, _) -> List.length fields = 2) datatype.constructors with
           | Some (_, [element; _], _) -> spell Type "::std::collections::VecDeque" ^ "<" ^ ty element ^ ">"
           | _ -> Internal_error.violated "a deque alias has a constructor of two fields")
        | Bool_alias -> spell Type "::core::primitive::bool"
        | Option_alias ->
          (match List.find_opt (fun (_, fields, _) -> fields <> []) datatype.constructors with
           | Some (_, [field], _) -> spell Type "::std::option::Option" ^ "<" ^ ty field ^ ">" | _ -> Internal_error.violated "an option alias has a constructor of one field")
        | Tuple_alias -> match datatype.constructors with
          | [_, [field], _] -> "(" ^ ty field ^ ",)"
          | [_, fields, _] -> "(" ^ String.concat ", " (List.map ty fields) ^ ")"
          | _ -> Internal_error.violated "a tuple alias has one constructor" in
      documentation (Doc_ir.with_sections datatype.documentation sections) ^^
        text (visibility datatype.destination.visibility ^ "type " ^ datatype.name ^ generics datatype.parameters ^ " = " ^ native ^ ";")
    | None ->
    if Option.is_some datatype.record_fields then match datatype.constructors, datatype.record_fields with
      | [_, fields, _], Some names ->
          documentation (Doc_ir.with_sections datatype.documentation sections) ^^
          header ^^ text ("struct " ^ datatype.name ^ generics datatype.parameters) ^^
            members (List.map2 (fun ((field : Functional_native.datatype_field), document) ty_field ->
                documentation document ^^ text (visibility field.visibility ^ field.name ^ ": " ^ ty ty_field ^ ","))
                (List.combine names datatype.field_documentation) fields
              @ Option.fold ~none:[] ~some:(fun (name, parameters) ->
                  [text ("pub " ^ name ^ ": " ^ marker parameters ^ ",")]) datatype.phantom)
      | _ -> Internal_error.violated "a record layout has one constructor"
    else if datatype.tuple then match datatype.constructors with
      | [_, fields, _] ->
          documentation (Doc_ir.with_sections datatype.documentation sections) ^^
          let fields = List.map (fun field -> visibility datatype.destination.visibility ^ ty field) fields
            @ Option.fold ~none:[] ~some:(fun (_, parameters) ->
                [visibility datatype.destination.visibility ^ marker parameters]) datatype.phantom in
          header ^^ text ("struct " ^ datatype.name ^ generics datatype.parameters ^
            (if fields = [] then "" else "(" ^ String.concat ", " fields ^ ")") ^ ";")
      | _ -> Internal_error.violated "a struct layout has one constructor"
    else documentation datatype.documentation ^^ header ^^ text ("enum " ^ datatype.name ^ generics datatype.parameters) ^^
      (* A variant's fields go on lines of their own past rustfmt's
         sixty-column width for a call's arguments. *)
      members (List.map (fun (name, fields, document) ->
          documentation document ^^ text name ^^
            (if fields = [] then empty else delimited "(" ")" 60 (List.map (fun field -> text (ty field)) fields)) ^^ text ",")
          datatype.constructors) in
  (* A datatype whose values recursive fields hold implements [Linked], to be
     freed a node at a time, and [Duplicate], to be copied so. Each arm
     takes a variant's fields: [unlink] moves the values of its links to the
     pending list, and [duplicate] copies its other fields into a node whose
     links are empty, pairing each link with the empty one its copy fills. *)
  let links (datatype : datatype) =
    let variants = List.map (fun (name, fields, _) ->
        let constructor = {path = (if Option.is_some datatype.record_fields || datatype.tuple then "Self" else "Self::" ^ name);
                           fields = Option.map (List.map (fun (field : Functional_native.datatype_field) -> field.name))
                               datatype.record_fields;
                           tuple = false; list = None; option = None; phantom = Option.map fst datatype.phantom} in
        (* Each field's local, the links and the other fields numbered apart. *)
        let _, _, kinds = List.fold_left (fun (links, others, kinds) field -> match field with
            | Boxed _ -> links + 1, others, `Link links :: kinds
            | Parameter _ | Named _ | Tuple _ | Shared _ | Slice _ | Callable _ | Opaque _ -> links, others + 1, `Field others :: kinds) (0, 0, []) fields in
        let kinds = List.rev kinds in
        let locals prefix = List.mapi (fun id kind ->
            let name = match kind with `Link number -> prefix ^ string_of_int number | `Field number -> "field" ^ string_of_int number in
            {id; name; ty = prop_type; boxed = false}) kinds in
        let used ~fields = List.fold_left (fun (used, id) kind -> match kind with
            | `Link _ -> Locals.add id 1 used, id + 1
            | `Field _ -> (if fields then Locals.add id 1 used else used), id + 1) (Locals.empty, 0) kinds |> fst in
        let sources = locals "link" in
        let linked = List.filter_map (fun ((source : local), kind) -> match kind with `Link _ -> Some source | `Field _ -> None)
            (List.combine sources kinds) in
        constructor, sources, locals "copy", used, linked) datatype.constructors in
    let parameters bound = generics (List.map (fun name -> name ^ bound) datatype.parameters) in
    let self = datatype.name ^ generics datatype.parameters in
    let item header items = text (header ^ " {") ^^ nest 4 (hardline ^^ separate hardline items) ^^ hardline ^^ text "}" in
    let pending = if List.exists (fun (_, _, _, _, linked) -> linked <> []) variants then "pending" else "_" in
    let unlink = item ("impl" ^ parameters "" ^ " " ^ spell Type (link_item "Linked") ^ " for " ^ self)
        [text ("fn unlink<'a>(&mut self, " ^ pending ^ ": &mut " ^ spell Type (link_item "Unlinked") ^ "<'a>)") ^^ hardline ^^
         text "where" ^^ nest 4 (hardline ^^ text "Self: 'a,") ^^ hardline ^^
         (if pending = "_" then text "{" ^^ hardline ^^ text "}" else
          block [text "match self " ^^ block (List.map (fun (constructor, sources, _, used, linked) ->
              if linked = [] then pattern constructor sources Locals.empty ^^ text " => {}"
              else pattern constructor sources (used ~fields:false) ^^ text " => " ^^
                     block (List.map (fun (link : local) -> text (link.name ^ ".unlink(pending);")) linked)) variants)])] in
    let clone value = Call ("::std::clone::Clone::clone", [value]) in
    let duplicate = item ("impl" ^ parameters (": " ^ spell Type "::std::clone::Clone") ^ " " ^ spell Type (link_item "Duplicate") ^
                          " for " ^ self)
        [text "fn duplicate<'a>" ^^ delimited "(" ")" max_int
           [text "&'a self"; text ("copy: &'a mut " ^ spell Type (link_item "Link") ^ "<Self>");
            text (pending ^ ": &mut " ^ spell Type (link_item "Copies") ^ "<'a>")] ^^ text " " ^^
         block (if pending = "_" then [call "copy.fill" [clone (Reference "self")] ^^ text ";"] else
           [text "match self " ^^ block (List.map (fun (constructor, sources, copies, used, linked) ->
                let shell = Construct (constructor, List.map (fun (source : local) ->
                    if List.memq source linked then Call (link_item "Link::empty", []) else clone (Local source)) sources) in
                if linked = [] then
                  pattern constructor sources (used ~fields:true) ^^ text " => " ^^ block [call "copy.fill" [shell] ^^ text ";"] else
                let pairs = List.filter_map (fun ((source : local), (copy : local)) ->
                    if List.memq source linked then
                      Some (call "pending.push" [Call (link_item "PendingCopy::new", [Local source; Local copy])] ^^ text ";")
                    else None) (List.combine sources copies) in
                let copied = pattern constructor copies (used ~fields:false) in
                pattern constructor sources (used ~fields:true) ^^ text " => " ^^ block
                  (binding (text "let copied") (Call ("copy.fill", [shell])) ::
                   if List.length variants = 1 then (text "let " ^^ copied ^^ text " = copied;") :: pairs
                   else [text "if let " ^^ copied ^^ text " = copied " ^^ block pairs])) variants)])] in
    unlink ^^ hardline ^^ hardline ^^ duplicate in
  let datatype (datatype : datatype) =
    if datatype.linked then declaration datatype ^^ hardline ^^ hardline ^^ links datatype else declaration datatype in
  let definition width (definition : definition) =
    Printed.reset printed;
    Printed.reset trailed_printed;
    if definition.constant then
      documentation definition.documentation ^^
        text (visibility definition.destination.visibility ^ "const " ^ definition.destination.name ^ ": " ^ ty definition.result ^ " = ")
        ^^ expression definition.body ^^ text ";"
    else
      let bounds = List.map (fun (source, name) ->
          let traits = (if Names.mem source definition.clone_variables then [spell Type "::std::clone::Clone"] else []) @
            (if Names.mem source definition.static_variables then ["'static"] else []) in
          text (name ^ if traits = [] then "" else ": " ^ String.concat " + " traits)) definition.generics @
        (noting := false;
         Fun.protect ~finally:(fun () -> noting := true) @@ fun () -> List.map (fun (callback : callable) ->
            (* A unit result is left unwritten, as in a callable's type. *)
            let returned = match[@warning "-4"] callback.result with Tuple [] -> "" | result -> " -> " ^ ty result in
            text (callback.name ^ ": " ^ spell Type (if callback.repeated then "::std::ops::Fn" else "::std::ops::FnOnce")) ^^
            (* rustfmt lays out a bound's arguments within the width of its
               whole parameter, as if the parameter's name were not before
               it: on one line whenever the bound alone, with the comma after
               it, would fit there. *)
            (if callback.arguments = [] then text "()" else
             let documents = List.map type_document callback.arguments in
             let arguments = text "(" ^^ separate (text ", ") documents ^^ text ")" in
             let listed = delimited "(" ")" max_int documents in
             choose (fun ~indent:_ ~column ~margin ->
                 match flat_width (arguments ^^ text returned) with
                 | Some width when column - String.length callback.name - 2 + width + 1 <= margin ->
                     text (Pretty.render ~width:max_int arguments)
                 | _ -> listed)) ^^
            text (returned ^
              (if callback.cloned then " + " ^ spell Type "::std::clone::Clone" else "") ^
              (if callback.escaping then " + 'static" else ""))) definition.callables) in
      let called_once name = List.exists (fun (callback : callable) ->
          callback.name = name && not callback.repeated) definition.callables in
      passable := List.fold_left (fun passable ((local : local), kind) -> match kind with
          | Parameter name when called_once name -> Locals.add local.id 1 passable
          | Shared (Parameter name) when List.exists (fun (callback : callable) -> callback.name = name) definition.callables ->
              Locals.add local.id 1 passable
          | Parameter _ | Named _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> passable) Locals.empty definition.parameters;
      (* Recognize a checked right fold over a native deque.  The callback is
         applied on unwind, so reverse iteration visits exactly the same
         values in the same order without native recursion. *)
      let folded = match[@warning "-4"] definition.parameters, definition.body with
        | [(f, _); (base, _); (list, _)],
          List_match (Local input, _, Local empty, head, tail,
            Invoke (operation, [Local element; Call (callee, [callback; Local initial; Local rest])]))
            when input.id = list.id && empty.id = base.id && operation.id = f.id &&
              element.id = head.id && initial.id = base.id && rest.id = tail.id &&
              callee = definition.destination.name &&
              (match callback with Callback local | Borrow (Callback local) -> local.id = f.id | _ -> false) ->
            Some (text (list.name ^ ".into_iter().rev().fold(" ^ base.name ^ ", |" ^ tail.name ^ ", " ^
              head.name ^ "| " ^ f.name ^ "(" ^ head.name ^ ", " ^ tail.name ^ "))"))
        | _ -> None in
      (* Any other self recursion that a loop can run does so. *)
      let recursion = if Option.is_some folded then None else recursion_loop definition in
      let updated = Option.fold ~none:[] ~some:(fun (recursion : recursion_loop) -> recursion.updated) recursion in
      (* A parameter the definition never reads keeps its name, marked
         unused by a leading underscore; one the loop assigns is mutable.
         Run as a loop, a definition no longer reads a parameter that its
         self calls only passed on unchanged. *)
      let rec loop_uses = function
        | Exit value -> uses value
        | Next assignments -> List.fold_left (fun used (_, value) -> add used (uses value)) Locals.empty assignments
        | Then (Push_back value, body) -> add (uses value) (loop_uses body)
        | Then (Push_frame values, body) -> List.fold_left (fun used value -> add used (uses value)) (loop_uses body) values
        | Bind (_, value, body) -> add (uses value) (loop_uses body)
        | Branch (value, branches) ->
            List.fold_left (fun used (_, _, body) -> add used (loop_uses body)) (uses value) branches
        | If (condition, yes, no) -> add (uses condition) (add (loop_uses yes) (loop_uses no))
        | Pop (list, _, empty, front) -> Locals.add list.id 1 (add (loop_uses empty) (loop_uses front)) in
      let body_uses = match recursion with
        | None -> uses definition.body
        | Some (recursion : recursion_loop) ->
            let resumed = Option.fold ~none:Locals.empty ~some:(fun (_, _, call) -> uses call) recursion.frames in
            add resumed (match recursion.shape with
                | Forever body -> loop_uses body
                | While (list, _, body, finished) -> Locals.add list.id 1 (add (loop_uses body) (uses finished))) in
      let used = List.fold_left (fun used (_, value) -> add used (uses value)) body_uses definition.conversions in
      let parameters = List.map (fun ((local : local), kind) ->
          text ((if List.mem local.id updated then "mut " else "") ^
          (if Locals.mem local.id used || String.starts_with ~prefix:"_" local.name then local.name else "_" ^ local.name) ^
            ": ") ^^ type_document kind) definition.parameters in
      let head = text (visibility definition.destination.visibility ^ "fn " ^ definition.destination.name) in
      let type_parameters = if bounds = [] then empty else text "<" ^^ separate (text ", ") bounds ^^ text ">" in
      let vertical opening closing items =
        opening ^^ nest 4 (concat (List.map (fun item -> hardline ^^ item ^^ text ",") items)) ^^ hardline ^^ closing in
      let flat_result = text (") -> " ^ ty definition.result ^ " {") in
      (* A result type too wide for its line, counted with its indentation
         twice as rustfmt counts it, breaks its type arguments or fields one
         per line. *)
      let result = match definition.result with
        | (Named (_, _ :: _) | Tuple (_ :: _ :: _)) as result when flat_width flat_result > Some (2 * width - 100) ->
            text ") -> " ^^ type_document result ^^ text " {"
        (* One that cannot break leaves the brace for a line of its own when
           the line, counted with its indentation twice as rustfmt counts it,
           is too wide. *)
        | _ when flat_width flat_result > Some (2 * width - 100) ->
            text (") -> " ^ ty definition.result) ^^ hardline ^^ text "{"
        | Parameter _ | Named _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> flat_result in
      (* rustfmt keeps a signature on one line when it fits, then puts the
         parameters one per line, and then the generic parameters too. *)
      let signature =
        let one_line = head ^^ type_parameters ^^ text "(" ^^ separate (text ", ") parameters ^^ flat_result in
        if flat_width one_line <= Some width then one_line
        (* Without parameters of either kind, the result stays on the line
           of the name while it fits there, the brace going below, and
           otherwise moves to a line of its own. *)
        else if parameters = [] && bounds = [] then
          let arrow = "-> " ^ ty definition.result in
          let same = head ^^ text ("() " ^ arrow) in
          if flat_width same <= Some width then same ^^ hardline ^^ text "{" else
          head ^^ text "()" ^^ hardline ^^
            (if flat_width (text (arrow ^ " {")) > Some (2 * width - 100) then text arrow ^^ hardline ^^ text "{"
             else text (arrow ^ " {"))
        else if parameters = [] then vertical (head ^^ text "<") (text ">(") bounds ^^ result
        (* rustfmt keeps the generic parameters on the line of the name
           only with three columns to spare. *)
        else if flat_width (head ^^ type_parameters ^^ text "(") <= Some (width - 3) then
          vertical (head ^^ type_parameters ^^ text "(") empty parameters ^^ result
        else vertical (vertical (head ^^ text "<") (text ">(") bounds) empty parameters ^^ result in
      let conversions = List.map (fun ((local : local), value) -> text ("let " ^ local.name ^ " = ") ^^ expression value ^^ text ";")
          definition.conversions in
      let body = match folded, recursion with
        | Some body, _ -> [body]
        | None, Some recursion -> loop_statements recursion
        | None, None -> statements definition.body in
      (* Clippy's limit of seven parameters is one that a faithful
         translation of a function of more cannot keep. *)
      let allowance =
        if List.length definition.parameters > 7 then text "#[allow(clippy::too_many_arguments)]" ^^ hardline else empty in
      documentation definition.documentation ^^ allowance ^^ signature ^^
        nest 4 (hardline ^^ separate hardline (conversions @ body)) ^^ hardline ^^ text "}" in
  (* Signatures write a natively presented type as the native type itself,
     so only a public one keeps its documented alias, as part of the API. *)
  let declarations = List.filter_map (fun (item : datatype) ->
      if Option.is_some item.alias && item.destination.visibility <> Layout.Public then None
      else Some (item.destination, `Datatype item)) program.datatypes @
    List.map (fun (item : definition) -> item.destination, `Definition item) program.definitions in
  (* Each file whose types mention an erased predicate declares its alias
     first, at the crate root. *)
  let rec predicate_in = function
    | Callable ([_], Tuple []) -> true
    | Parameter _ -> false
    | Named (_, types) | Tuple types -> List.exists predicate_in types
    | Boxed value | Shared value | Slice value -> predicate_in value
    | Callable (arguments, result) | Opaque (arguments, result) -> List.exists predicate_in (result :: arguments) in
  let rec predicate_typed value =
    (match[@warning "-4"] value with
     | Closure closure -> List.exists (fun (_, kind) -> predicate_in kind) closure.parameters
     | _ -> false) || List.exists predicate_typed (children value) in
  let mentions_predicate = function
    | `Datatype (item : datatype) ->
        List.exists (fun (_, fields, _) -> List.exists predicate_in fields) item.constructors ||
        Option.fold ~none:false ~some:(fun (layer, _) -> predicate_in layer) item.lazy_layer
    | `Definition (item : definition) ->
        List.exists (fun (_, kind) -> predicate_in kind) item.parameters || predicate_in item.result ||
        List.exists (fun (callback : callable) -> List.exists predicate_in (callback.result :: callback.arguments))
          item.callables ||
        predicate_typed item.body || List.exists (fun (_, value) -> predicate_typed value) item.conversions in
  let predicate_files = List.filter_map (fun ((destination : Layout.destination), item) ->
      if mentions_predicate item then Some destination.file else None) declarations |> List.sort_uniq String.compare in
  let declarations = List.map (fun file ->
      {Layout.name = program.predicate; file; modules = []; visibility = Layout.Public}, `Predicate) predicate_files @
    List.map (fun ((file, modules, aliased), name) ->
        {Layout.name; file; modules; visibility = Layout.Public}, `Alias (name, [], aliased, Layout.Public)) program.aliases @
    List.map (fun ((destination : Layout.destination), parameters, aliased) ->
        destination, `Alias (destination.name, parameters, aliased, destination.visibility)) program.field_aliases @
    declarations in
  (* Each file declaring a recursive datatype defines its links last at its
     crate root, with the implementations for each native option or tuple
     type a link holds. *)
  let held = List.concat_map (fun ((destination : Layout.destination), item) -> match item with
      | `Datatype (item : datatype) -> List.concat_map (fun (_, fields, _) -> List.filter_map (function
          | Boxed (Named ("::core::option::Option", _)) -> Some (destination.file, `Option)
          | Boxed (Tuple fields) -> Some (destination.file, `Tuple (List.length fields))
          | Boxed _ -> Some (destination.file, `Datatype)
          | Parameter _ | Named _ | Tuple _ | Shared _ | Slice _ | Callable _ | Opaque _ -> None) fields) item.constructors
      | _ -> []) declarations |> List.sort_uniq compare in
  let declarations = declarations @ List.map (fun file ->
      {Layout.name = program.link; file; modules = []; visibility = Layout.Public},
      `Link (List.filter_map (fun (holder, kind) -> if holder = file then Some kind else None) held))
      (List.sort_uniq String.compare (List.map fst held)) in
  (* The lint's [allow] follows an item's documentation. *)
  let allowing_complexity rendered =
    if !most_complex <= 250 then rendered
    else
      let lines = String.split_on_char '\n' rendered in
      let rec place = function
        | line :: rest when String.starts_with ~prefix:"///" (String.trim line) -> line :: place rest
        | rest -> "#[allow(clippy::type_complexity)]" :: rest in
      String.concat "\n" (place lines) in
  let render depth = function
    | `Datatype item ->
        most_complex := 0; allowing_complexity (Pretty.render ~width:(100 - 4 * depth) (datatype item))
    | `Definition item ->
        let width = 100 - 4 * depth in
        most_complex := 0; allowing_complexity (Pretty.render ~width (definition width item))
    | `Predicate ->
        "/// A predicate on `T` whose proposition is erased: no computation inspects\n" ^
        "/// it, so only its type matters.\n" ^
        "pub type " ^ program.predicate ^ "<T> = " ^ spell Type "::std::rc::Rc" ^ "<dyn " ^ spell Type "::std::ops::Fn" ^ "(T)>;"
    | `Link held ->
        (* A native option or tuple a link holds is copied whole, and freed
           as Rust frees it. *)
        let native generics bounded self =
          "\n\n    impl" ^ generics ^ " Linked for " ^ self ^ " {\n" ^
          "        fn unlink<'a>(&mut self, _: &mut Unlinked<'a>)\n        where\n            Self: 'a,\n        {\n        }\n    }\n\n" ^
          "    impl" ^ bounded ^ " Duplicate for " ^ self ^ " {\n" ^
          "        fn duplicate<'a>(&'a self, copy: &'a mut Link<Self>, _: &mut Copies<'a>) {\n" ^
          "            copy.fill(Clone::clone(self));\n        }\n    }" in
        let natives = List.filter_map (function
            | `Option -> Some (native "<T>" "<T: Clone>" "Option<T>")
            | `Tuple arity ->
                let names = List.init arity (fun index -> "T" ^ string_of_int index) in
                Some (native ("<" ^ String.concat ", " names ^ ">")
                        ("<" ^ String.concat ", " (List.map (fun name -> name ^ ": Clone") names) ^ ">")
                        ("(" ^ String.concat ", " names ^ ")"))
            | `Datatype -> None) held in
        Printf.sprintf {|/// The owned values of recursive fields, freed and copied one node at a time.
///
/// A datatype holds the value of each recursive field in a [`Link`]. Freeing
/// or copying a linked value works through an explicit list of the nodes
/// still to visit, so a value of any depth is freed and copied without
/// recursing on the call stack once for each of its levels.
pub mod %s {
    use std::cmp::Ordering;
    use std::fmt;
    use std::ops::Deref;

    /// The value of a recursive field, owned on the heap.
    ///
    /// A link is empty only while the value holding it is freed or copied.
    pub struct Link<T: Linked>(Option<Box<T>>);

    /// The values still to be freed.
    pub type Unlinked<'a> = Vec<Box<dyn Linked + 'a>>;

    /// The copies still to be made.
    pub type Copies<'a> = Vec<PendingCopy<'a>>;

    /// A copy still to be made: of a linked value, into an empty link.
    pub struct PendingCopy<'a>(Box<dyn FnOnce(&mut Copies<'a>) + 'a>);

    /// A type whose values may hold others through links.
    pub trait Linked {
        /// Moves the values this one holds through its links to `pending`,
        /// leaving its links empty, so that freeing it frees one node.
        fn unlink<'a>(&mut self, pending: &mut Unlinked<'a>)
        where
            Self: 'a;
    }

    /// A type whose values are copied one node at a time.
    pub trait Duplicate: Linked + Sized {
        /// Fills the empty link `copy` with a copy of this value whose own
        /// links are empty, and adds their copies to `pending`.
        fn duplicate<'a>(&'a self, copy: &'a mut Link<Self>, pending: &mut Copies<'a>);
    }

    const HELD: &str = "a link holds its value until the value is freed";

    impl<T: Linked> Link<T> {
        /// The link holding `value`.
        pub fn new(value: T) -> Self {
            Link(Some(Box::new(value)))
        }

        /// The value this link holds.
        pub fn into_inner(mut self) -> T {
            *self.0.take().expect(HELD)
        }

        /// A link to be filled while its value is copied.
        pub(crate) fn empty() -> Self {
            Link(None)
        }

        /// Makes this empty link hold `value`, returning it.
        pub(crate) fn fill(&mut self, value: T) -> &mut T {
            self.0.insert(Box::new(value))
        }

        /// Moves the value this link holds to `pending`.
        pub(crate) fn unlink<'a>(&mut self, pending: &mut Unlinked<'a>)
        where
            T: 'a,
        {
            if let Some(value) = self.0.take() {
                pending.push(value);
            }
        }
    }

    impl<'a> PendingCopy<'a> {
        /// The copy of the value `link` holds into the empty link `copy`.
        pub(crate) fn new<T: Duplicate>(link: &'a Link<T>, copy: &'a mut Link<T>) -> Self {
            PendingCopy(Box::new(move |pending| link.duplicate(copy, pending)))
        }
    }

    impl<T: Linked> Drop for Link<T> {
        fn drop(&mut self) {
            let mut pending = Vec::new();
            self.unlink(&mut pending);
            while let Some(mut value) = pending.pop() {
                value.unlink(&mut pending);
            }
        }
    }

    impl<T: Duplicate> Clone for Link<T> {
        fn clone(&self) -> Self {
            let mut copy = Link::empty();
            {
                let mut pending = vec![PendingCopy::new(self, &mut copy)];
                while let Some(PendingCopy(next)) = pending.pop() {
                    next(&mut pending);
                }
            }
            copy
        }
    }

    impl<T: Linked> Deref for Link<T> {
        type Target = T;

        fn deref(&self) -> &T {
            self.0.as_deref().expect(HELD)
        }
    }

    impl<T: Linked + fmt::Debug> fmt::Debug for Link<T> {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            (**self).fmt(formatter)
        }
    }

    impl<T: Linked + PartialEq> PartialEq for Link<T> {
        fn eq(&self, other: &Self) -> bool {
            **self == **other
        }
    }

    impl<T: Linked + Eq> Eq for Link<T> {}

    impl<T: Linked + PartialOrd> PartialOrd for Link<T> {
        fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
            (**self).partial_cmp(&**other)
        }
    }

    impl<T: Linked + Ord> Ord for Link<T> {
        fn cmp(&self, other: &Self) -> Ordering {
            (**self).cmp(&**other)
        }
    }%s
}|} program.link (String.concat "" natives)
    | `Alias (name, parameters, aliased, access) ->
        (if parameters = [] then "/// A ground type, named once.\n" else "/// A field's type, named once.\n") ^
        Pretty.render ~width:(100 - 4 * depth) (Pretty.group (Pretty.text (visibility access ^ "type " ^ name ^ generics parameters ^ " =") ^^
          Pretty.nest 4 (Pretty.space ^^ Pretty.text (written aliased ^ ";")))) in
  let rank = function Layout.Private -> 0 | Crate -> 1 | Public -> 2 in
  (* Every name a file declares, including generic parameters and locals, so
     that no imported or prelude spelling can be captured by one of them. *)
  let rec locals = function
    | Local local | Callback local | Owned_callback local -> [local.name]
    | Borrow value | Dereference value -> locals value
    | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ -> []
    | Convert (_, _, value) | Normalize_unsigned (_, value) | Negate value | Clone value | Box value | Shared_callable value | Project (value, _, _)
    | Observation (value, _, _) -> locals value
    | Conjoin (first, second) | Disjoin (first, second) | Equal (first, second) -> locals first @ locals second
    | Conditional (condition, yes, no) -> locals condition @ locals yes @ locals no
    | Word (_, operands) | Call (_, operands) | Construct (_, operands) -> List.concat_map locals operands
    | Invoke (local, arguments) -> local.name :: List.concat_map locals arguments
    | Invoke_value (value, arguments) -> locals value @ List.concat_map locals arguments
    | List_empty -> []
    | List_cons (head, tail, element, collection) -> element.name :: collection.name :: locals head @ locals tail
    | List_match (value, collection, nil, head, tail, cons) ->
        collection.name :: head.name :: tail.name :: locals value @ locals nil @ locals cons
    | Let (local, value, body) -> local.name :: locals value @ locals body
    | Closure closure -> List.map (fun ((local : local), _) -> local.name) closure.parameters @
        List.concat_map (fun ((local : local), value) -> local.name :: locals value) closure.initializers @ locals closure.body
    | Match (value, branches) -> locals value @ List.concat_map (fun (_, fields, body) ->
        List.map (fun (local : local) -> local.name) fields @ locals body) branches
    | Vector (operation, operands) ->
        (match operation with
         | Vector_get (_, index) -> [index.name]
         | Vector_set (_, array, index, slot) -> [array.name; index.name; slot.name]
         | Vector_modify (_, index, array, slot, field) -> [index.name; array.name; slot.name; field.name]
         | Vector_push array -> [array.name]
         | Vector_length _ | Vector_make _ | Vector_fold _ | Vector_scan _ -> []) @ List.concat_map locals operands in
  let declared items = List.concat_map (fun (_, item) ->
      match item with
      | `Datatype (item : datatype) -> (Target_path.Type, item.name) :: List.map (fun name -> Target_path.Type, name) item.parameters
      | `Predicate -> [Target_path.Type, program.predicate]
      | `Link _ -> [Target_path.Module, program.link]
      | `Alias (name, parameters, _, _) -> (Target_path.Type, name) :: List.map (fun name -> Target_path.Type, name) parameters
      | `Definition (item : definition) ->
          (Target_path.Value, item.destination.name) ::
          List.map (fun (_, name) -> Target_path.Type, name) item.generics @
          List.map (fun (callback : callable) -> Target_path.Type, callback.name) item.callables @
          List.map (fun name -> Target_path.Value, name)
            (List.map (fun ((local : local), _) -> local.name) item.parameters
             @ List.map (fun ((local : local), _) -> local.name) item.conversions
             @ List.concat_map (fun (_, value) -> locals value) item.conversions @ locals item.body)) items in
  (* Rust names and [use] declarations belong to one module, so each module
     has its own scope of the names it declares, and its own imports. *)
  let rec module_items prefix declarations =
    Search_control.step control;
    let local = List.filter (fun ((destination : Layout.destination), _) -> destination.modules = prefix) declarations in
    let children = List.filter_map (fun ((destination : Layout.destination), _) ->
        List.nth_opt destination.modules (List.length prefix)) declarations |> List.sort_uniq String.compare in
    (* A module's own name would read as itself, so it is not imported there. *)
    let own = match List.rev prefix with name :: _ -> [Target_path.Module, name] | [] -> [] in
    at_root := prefix = [];
    scope := Target_path.scope Rust
        ~declared:(own @ List.map (fun child -> Target_path.Module, child) children @ declared local);
    let here = List.map (fun ((destination : Layout.destination), item) ->
        printing := (destination.file, destination.modules);
        renamed := (match item with
          | `Definition _ -> Option.value (List.assoc_opt destination program.field_names) ~default:[]
          | _ -> []);
        render (List.length prefix) item) local in
    let imports = Target_path.imports !scope in
    let nested = List.map (fun child ->
        let members = List.filter (fun ((destination : Layout.destination), _) ->
            List.nth_opt destination.modules (List.length prefix) = Some child) declarations in
        let access = List.fold_left (fun access ((destination : Layout.destination), _) ->
            if rank destination.visibility > rank access then destination.visibility else access) Layout.Private members in
        let body = module_items (prefix @ [child]) members in
        visibility access ^ "mod " ^ child ^ " {\n" ^
          (String.split_on_char '\n' body |> List.map (fun line -> if line = "" then "" else "    " ^ line) |> String.concat "\n") ^ "\n}") children in
    (if imports = [] then "" else String.concat "\n" imports ^ "\n\n") ^ String.concat "\n\n" (here @ nested) in
  let parents = List.map (fun (datatype : datatype) -> datatype.documentation) program.datatypes in
  let destination = Layout.destinations program.source.values in
  let companion = List.filter_map (fun (item : Functional_program.definition) ->
      Option.map (fun document -> "## " ^ Layout.qualified ~separator:"::" (Internal_error.expected "Layout.destinations" (destination item.symbol.constant)) ^ "\n\n" ^
        (Doc_ir.markdown ~target_language:"rust" ~linker document).companion)
        (Functional_native.definition_documentation parents item)) program.source.source.order @
      List.filter_map (fun (datatype : datatype) -> Option.map (fun document -> "## " ^ Layout.qualified ~separator:"::" datatype.destination ^ "\n\n" ^
          (Doc_ir.markdown ~target_language:"rust" ~linker document).companion) datatype.documentation) program.datatypes @
      List.concat_map (fun (datatype : datatype) -> List.filter_map (fun (name, _, documentation) ->
          Option.map (fun doc ->
            let path = Layout.qualified ~separator:"::" datatype.destination in
            let label = if datatype.tuple then path ^ " (constructor)"
              else if Option.is_some datatype.alias || Option.is_some datatype.record_fields
              then path ^ " (source constructor " ^ name ^ ")" else path ^ "::" ^ name in
            "## " ^ label ^ "\n\n" ^ (Doc_ir.markdown ~target_language:"rust" ~linker doc).companion) documentation)
        datatype.constructors) program.datatypes @
      List.concat_map (fun (datatype : datatype) -> match datatype.record_fields with
          | None -> []
          | Some fields -> List.filter_map (fun ((field : Functional_native.datatype_field), document) ->
              Option.map (fun document -> "## " ^ Layout.qualified ~separator:"::" datatype.destination ^ "::" ^ field.name ^ "\n\n" ^
                  (Doc_ir.markdown ~target_language:"rust" ~linker document).companion) document)
              (List.combine fields datatype.field_documentation)) program.datatypes in
  let companion = companion @ List.map (fun (label, document) ->
      Search_control.step control;
      let rendered = Doc_ir.markdown ~target_language:"rust" ~linker document in
      notices := rendered.notices @ !notices;
      "## " ^ label ^ "\n\n" ^ rendered.companion) program.unsigned_documents in
  let units = List.fold_left (fun units (((destination : Layout.destination), _) as declaration) ->
      Search_control.step control;
      Files.add destination.file (declaration :: Option.value ~default:[] (Files.find_opt destination.file units)) units)
      Files.empty declarations in
  let artifacts = Files.bindings units |> List.map (fun (file, local) ->
      let local = List.rev local in
      {Native.path = file; role = Source; contents = module_items [] local ^ "\n"}) in
  {Native.artifacts = artifacts @
        (if companion = [] then [] else [{Native.path = "graded-docs.md"; role = Documentation; contents = String.concat "\n\n" companion}]);
      notices = List.sort_uniq String.compare !notices;
      clones = program.clones;
      assumptions = Native_assumptions.common ~language:"Rust" @
        ["Each generated Rust source file is an independent library crate; cross-file native linking is not supplied";
         "Owning data declarations, recursive links, moves and Clone implement the selected source relations; allocation succeeds";
         "Cloning a recursive value copies every node it owns, so a value that shares a subtree in the source costs its whole size to clone; links free and copy their values a node at a time, but a value held otherwise than by a link, such as an element of a native list, and the derived comparisons and Debug output recurse on the native call stack once for each level"] @
        (if List.exists (fun entry -> Option.is_some (Mapping_unsigned.project entry)) (Mapping.entries program.source.mappings) then
          ["Native unsigned storage and boundary masking implement the selected checked source views; target semantics and serialization remain unproved"] else []) @
        (if List.exists (fun (datatype : datatype) -> datatype.ordered) program.datatypes then
          ["Derived PartialOrd and Ord compare variants in declaration order and then fields from left to right, as the source's derived representation order does; a native natural model's type orders as its selected comparison, and a type argument of a generic ordered type orders as its own source instance"] else []) @
        (if program.arithmetic then ["Native modular addition implements each selected checked unsigned addition; its receipt certifies the source operation, not the target arithmetic"] else []) @
        (if program.conversions then ["Native conversions between unsigned storage and the natural model implement each selected view's own encode and decode; the view's checked representation laws certify the source conversions, not the target code"] else []) @
        (if program.source.codata = [] then [] else
           ["A codata value is a shared LazyCell of a layer of its observations: forcing it computes each observation once, cloning shares the cell, and reading a field of the forced layer implements that observation; the codata package's coinduction makes these observations determine the source value"]) @
        Native_assumptions.corecursion program.source.source @
        Native_assumptions.mappings program.source.mappings}

let serialize ?control ?(on_event = fun _ -> ()) _ ~linker program =
  let control = Search_control.resolve control in
  match Rust_check.problems ~control program with
  | [] -> Ok (emit ~control ~linker program)
  | faults ->
      let by_source = List.fold_left (fun by_source (source, problem) -> match source with
          | Some constant -> Terms.update constant (fun found -> Some (problem :: Option.value ~default:[] found)) by_source
          | None -> by_source) Terms.empty faults in
      Terms.iter (fun constant problems ->
          on_event {Functional_native.constant; state = Failed; problems = List.rev problems; cause = None}) by_source;
      Error (List.map snd faults)
