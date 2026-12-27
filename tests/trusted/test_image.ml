(* Kernel theory images: theorems round-trip with their exact sequents,
   grades and axiom dependencies; a theorem is refused once a declaration
   it depends on means something else, and malformed bytes are refused. *)

open Graded
open Kernel
open Syntax
open Check

let p = make_variable ("p", prop_type)

(* [c] defined by [rhs] over the initial signature. *)
let defined name rhs = new_basic_definition Signature.initial (make_equation (make_variable (name, prop_type), rhs))

let same_theorem left right =
  let lc, lh, lt, lg = destruct_theorem left and rc, rh, rt, rg = destruct_theorem right in
  List.equal term_equal lc rc && List.equal (fun a b -> alpha_compare a b = 0) lh rh
  && alpha_compare lt rt = 0 && World.equal lg rg
  && List.for_all (fun axiom -> List.mem axiom (axiom_dependencies right)) (axiom_dependencies left)

(* Equality of theorems over different signatures: declarations by name. *)
let rec same_type left right = match left, right with
  | Type_variable a, Type_variable b -> String.equal a b
  | Type_application (f, xs, _), Type_application (g, ys, _) ->
      String.equal f.name g.name && List.equal same_type xs ys
  | _ -> false

let rec same_term left right = match left, right with
  | Variable { var_name = a; var_ty = s; _ }, Variable { var_name = b; var_ty = t; _ } -> String.equal a b && same_type s t
  | Constant (f, s), Constant (g, t) -> String.equal f.name g.name && same_type s t
  | Application (f, x, _), Application (g, y, _) -> same_term f g && same_term x y
  | Abstraction (f, x, _), Abstraction (g, y, _) -> same_term (var_term f) (var_term g) && same_term x y
  | _ -> false

let same_statement left right =
  let lc, lh, lt, lg = destruct_theorem left and rc, rh, rt, rg = destruct_theorem right in
  List.equal same_term lc rc && List.equal same_term lh rh && same_term lt rt && World.equal lg rg

(* An image's bytes as their tables, to craft what no encoder writes: each
   type and term entry as its integers, the theorems and declarations by
   their fields, and back. *)
module Raw = struct
  type theorem = { context : int list; hyps : int list; c : int; grade : int; uses : int list }
  type declared =
    | Constant of int * int * int * int list * string
    | Type of int * int * int list * int * string
  type t = {
    format : int; strings : string list; declarations : (int * int * string) list;
    types : int list list; terms : int list list; theorems : theorem list;
    type_roots : int list; term_roots : int list; declared : declared list;
  }

  let magic = "GRADED-KERNEL-IMAGE\n"
  let print_length = 32

  let parse bytes =
    let position = ref (String.length magic) in
    let int () =
      let rec go shift acc =
        let value = Char.code bytes.[!position] in
        incr position;
        let acc = acc lor ((value land 0x7f) lsl shift) in
        if value land 0x80 = 0 then acc else go (shift + 7) acc in
      go 0 0 in
    let raw n = let text = String.sub bytes !position n in position := !position + n; text in
    let many f = List.init (int ()) (fun _ -> f ()) in
    let format = int () in
    let strings = many (fun () -> raw (int ())) in
    let declarations = many (fun () -> let kind = int () in let name = int () in kind, name, raw print_length) in
    let types = many (fun () -> match int () with
        | 0 -> [0; int ()]
        | tag -> let symbol = int () in tag :: symbol :: many int) in
    let terms = many (fun () -> let tag = int () in let a = int () in let b = int () in [tag; a; b]) in
    let theorems = many (fun () ->
        let context = many int in let hyps = many int in let c = int () in let grade = int () in
        {context; hyps; c; grade; uses = many int}) in
    let type_roots = many int in
    let term_roots = many int in
    let declared = many (fun () -> match int () with
        | 0 -> let name = int () in let predicate = int () in let support = int () in let uses = many int in
            Constant (name, predicate, support, uses, raw print_length)
        | _ -> let name = int () in let rep = int () in let parameters = many int in let predicate = int () in
            Type (name, rep, parameters, predicate, raw print_length)) in
    {format; strings; declarations; types; terms; theorems; type_roots; term_roots; declared}

  let unparse image =
    let buffer = Buffer.create 4096 in
    let rec int n = if n < 0x80 then Buffer.add_char buffer (Char.chr n)
      else (Buffer.add_char buffer (Char.chr (n land 0x7f lor 0x80)); int (n lsr 7)) in
    let many f items = int (List.length items); List.iter f items in
    Buffer.add_string buffer magic;
    int image.format;
    many (fun text -> int (String.length text); Buffer.add_string buffer text) image.strings;
    many (fun (kind, name, print) -> int kind; int name; Buffer.add_string buffer print) image.declarations;
    many (function
        | [0; name] -> int 0; int name
        | tag :: symbol :: args -> int tag; int symbol; many int args
        | _ -> invalid_arg "type entry") image.types;
    many (List.iter int) image.terms;
    many (fun {context; hyps; c; grade; uses} -> many int context; many int hyps; int c; int grade; many int uses) image.theorems;
    many int image.type_roots;
    many int image.term_roots;
    many (function
        | Constant (name, predicate, support, uses, print) ->
            int 0; int name; int predicate; int support; many int uses; Buffer.add_string buffer print
        | Type (name, rep, parameters, predicate, print) ->
            int 1; int name; int rep; many int parameters; int predicate; Buffer.add_string buffer print) image.declared;
    Buffer.contents buffer

  let with_theorem index change image =
    {image with theorems = List.mapi (fun i theorem -> if i = index then change theorem else theorem) image.theorems}

  let with_declared index change image =
    {image with declared = List.mapi (fun i declared -> if i = index then change declared else declared) image.declared}
end

let authority = Image.claim ()

let () =
  let signature, definition = defined "c" (make_conjunction (truth_term, truth_term)) in
  let c = make_constant signature ("c", []) in
  let hypothetical = Kernel.assume ~context:(Context.of_terms [p]) (make_conjunction (p, c)) in
  let classical = lift World.classical (Kernel.reflexivity c) in
  let eta = Option.get (axiom signature "eta_ax") in
  let choice = Option.get (axiom signature "choice") in
  let theorems = [definition; hypothetical; classical; eta; choice] in
  let bytes = Image.encode signature theorems in
  run "theorems round-trip with exact sequents, grades and axiom dependencies" (fun () ->
      let image = Image.decode bytes in
      check "every theorem is recorded" (Image.size image = List.length theorems);
      let before = Image.admitted () in
      List.iteri (fun index original ->
          let admitted = Image.theorem authority signature image index in
          check ("theorem " ^ string_of_int index ^ " has its sequent, grade and axioms") (same_theorem original admitted);
          check ("theorem " ^ string_of_int index ^ " keeps exactly its axiom dependencies")
            (axiom_dependencies original = axiom_dependencies admitted);
          check ("theorem " ^ string_of_int index ^ " is admitted by its signature") (Signature.admits signature admitted))
        theorems;
      check "the kernel counts admitted theorems" (Image.admitted () = before + List.length theorems);
      check "a classical theorem stays classical"
        (World.equal (grade (Image.theorem authority signature image 2)) World.classical);
      check "the choice schema keeps its world and dependency"
        (World.equal (grade (Image.theorem authority signature image 4)) World.choice
         && List.mem "choice" (axiom_dependencies (Image.theorem authority signature image 4))));
  run "a theorem at every world round-trips, its grade stored as the world's position" (fun () ->
      let lifted = List.map (fun world -> lift world (Kernel.reflexivity c)) World.all in
      let bytes = Image.encode signature lifted in
      let image = Image.decode bytes and raw = Raw.parse bytes in
      List.iteri (fun position world ->
          let name = World_name.name world in
          check ("the theorem at " ^ name ^ " keeps its grade")
            (World.equal (grade (Image.theorem authority signature image position)) world);
          check ("the grade " ^ name ^ " is stored as " ^ string_of_int position)
            ((List.nth raw.theorems position).grade = position)) World.all);
  run "whole images encode shared defining bodies" (fun () ->
      let rec grow depth body =
        if depth = 0 then body else grow (depth - 1) (make_conjunction (body, body)) in
      let signature, _ = defined "shared" (grow 28 truth_term) in
      let image = Image.decode (Image.encode ~origin:Signature.initial signature []) in
      check "the shared definition is recorded" (Image.declarations image = 1);
      let restored = Image.declare authority Signature.initial image in
      check "the shared definition is restored"
        (Option.is_some (Kernel.definition restored "shared")));
  run "a larger signature with the same declarations admits the theorems" (fun () ->
      let extended, _ = new_basic_definition signature (make_equation (make_variable ("d", prop_type), c)) in
      let image = Image.decode bytes in
      check "the hypothetical theorem is admitted into an extension"
        (same_theorem hypothetical (Image.theorem authority extended image 1)));
  run "a theorem is refused once a declaration it depends on changes meaning" (fun () ->
      let other, _ = defined "c" falsity_term in
      let image = Image.decode bytes in
      refused_by_kernel "a redefined constant refuses its definition's theorem" "image: constant c no longer means what it meant"
        (fun () -> Image.theorem authority other image 0);
      refused_by_kernel "a redefined constant refuses a theorem mentioning it" "image: constant c no longer means what it meant"
        (fun () -> Image.theorem authority other image 1);
      check "a theorem mentioning nothing redefined is still admitted"
        (same_theorem eta (Image.theorem authority other image 3)));
  run "theorems read from separate images share their common terms" (fun () ->
      let first = Image.theorem authority signature (Image.decode bytes) 1 in
      let second = Image.theorem authority signature (Image.decode (Image.encode signature [hypothetical])) 0 in
      check "the two readings have one conclusion, physically" (conclusion first == conclusion second);
      let a = make_variable ("a", prop_type) in
      let other = Kernel.assume ~context:(Context.of_terms [a]) (make_conjunction (a, c)) in
      let third = Image.theorem authority signature (Image.decode (Image.encode signature [other])) 0 in
      let operand term = match term with Application (_, operand, _) -> operand | _ -> term in
      check "a different statement shares the subterm it has in common"
        (operand (conclusion third) == operand (conclusion first));
      check "and is not confused with the other statement" (not (term_equal (conclusion third) (conclusion first))));
  run "a statement of copies built apart is encoded in time linear in its nodes, each charged once" (fun () ->
      (* Each level of the tree is one structure in many copies, each built
         apart: a table hashing nodes by structure would hold every copy of
         a level in one bucket, and encoding would take time quadratic in
         their number, about a minute at this depth. *)
      let rec tree depth = if depth = 0 then make_conjunction (p, p) else make_conjunction (tree (depth - 1), tree (depth - 1)) in
      let depth = 16 in
      let theorem = Kernel.assume ~context:(Context.of_terms [p]) (tree depth) in
      let started = Unix.gettimeofday () in
      let bytes, charges = Work_budget.measured (fun () -> Image.encode signature [theorem]) in
      let elapsed = Unix.gettimeofday () -. started in
      (* A conjunction is two application nodes and one occurrence of the
         constant ∧, which is written at each occurrence; the variable p is
         written once. *)
      let conjunctions = 1 lsl (depth + 1) - 1 in
      let nodes = 2 * conjunctions in
      check_eq "each compound node is charged once as its declarations are read and once as it is written, each leaf as it is written"
        ~show:string_of_int (2 * nodes + conjunctions + 1) charges;
      check (Printf.sprintf "the encoding takes time linear in the nodes (%.2f seconds)" elapsed) (elapsed < 10.);
      check "the copies are recorded as one node of each structure"
        (String.equal bytes (Image.encode signature [Kernel.share theorem])));
  run "compound type copies have the same image as shared types" (fun () ->
      let make () = make_type signature ("fun", [prop_type; prop_type]) in
      let common = make () in
      let copies = List.init 2048 (fun _ -> make ()) in
      check "the copies are structurally equal and physically distinct"
        (List.for_all (fun copy -> type_equal copy common && copy != common) copies);
      let shared = List.map (fun _ -> common) copies in
      check "type identities do not enter the image"
        (String.equal (Image.encode ~types:copies signature []) (Image.encode ~types:shared signature [])));
  run "an observed deadline stops an encoding as it writes" (fun () ->
      let rec tree depth = if depth = 0 then make_conjunction (p, p) else make_conjunction (tree (depth - 1), tree (depth - 1)) in
      let theorem = Kernel.assume ~context:(Context.of_terms [p]) (tree 12) in
      let polls = ref 0 in
      (* A control cancelled at its fifth poll, as a deadline expires. *)
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> incr polls; !polls >= 5)} in
      let stopped = match Search_control.observe control (fun () -> Image.encode signature [theorem]) with
        | _ -> false
        | exception Search_control.Cancelled -> true in
      check "the encoding is stopped at its fifth poll, long before it ends" (stopped && !polls = 5));
  run "an undeclared name refuses the theorem" (fun () ->
      refused_by_kernel "a constant missing from the receiving signature" "image: constant c is not declared"
        (fun () -> Image.theorem authority Signature.initial (Image.decode bytes) 1));
  run "malformed images are refused" (fun () ->
      refused_by_kernel "a truncated image" "image: malformed input: it ends early"
        (fun () -> Image.decode (String.sub bytes 0 (String.length bytes - 1)));
      refused_by_kernel "trailing bytes" "image: malformed input: bytes follow the declarations" (fun () -> Image.decode (bytes ^ "\000"));
      refused_by_kernel "another magic" "image: not a kernel image"
        (fun () -> Image.decode ("X" ^ String.sub bytes 1 (String.length bytes - 1)));
      refused_by_kernel "an empty input" "image: not a kernel image" (fun () -> Image.decode "");
      refused_by_kernel "a count that overflows into the sign bit" "image: malformed integer"
        (fun () -> Image.decode ("GRADED-KERNEL-IMAGE\n" ^ String.make 1 (Char.chr Image.format)
                                 ^ "\xff\xff\xff\xff\xff\xff\xff\xff\x7f"));
      (* Every single-byte truncation is refused rather than misread. *)
      check "every proper prefix is refused as a malformed image"
        (List.for_all (fun length -> match Image.decode (String.sub bytes 0 length) with
             | _ -> false
             | exception Kernel.Refused {reason = message; _} -> String.starts_with ~prefix:"image: " message)
            (List.init (String.length bytes) Fun.id)));
  run "mutated images are refused or admit only what the kernel checks, and raise nothing else" (fun () ->
      let random = Random.State.make [|20261222|] in
      let outcomes = ref (0, 0) in
      let settle mutated =
        (* A mutation that still decodes must still be admitted or refused by the kernel, theorem by theorem. *)
        match Image.decode mutated with
        | image ->
            for index = 0 to Image.size image - 1 do
              match Image.theorem authority signature image index with
              | admitted -> check "an admitted theorem is admitted by its signature" (Signature.admits signature admitted)
              | exception Kernel.Refused _ -> ()
            done;
            outcomes := (fst !outcomes + 1, snd !outcomes)
        | exception Kernel.Refused {reason = message; _} ->
            check "a refusal says it concerns the image" (String.starts_with ~prefix:"image: " message);
            outcomes := (fst !outcomes, snd !outcomes + 1) in
      let length = String.length bytes in
      for position = 0 to length - 1 do
        List.iter (fun mutation ->
            let mutated = Bytes.of_string bytes in
            Bytes.set mutated position (Char.chr (mutation (Char.code (Bytes.get mutated position))));
            settle (Bytes.to_string mutated))
          [(fun byte -> byte lxor 1); (fun byte -> byte lxor 0x80); (fun _ -> 0); (fun _ -> 0xff); (fun byte -> (byte + 1) land 0xff)]
      done;
      for _ = 1 to 400 do
        let mutated = Bytes.of_string bytes in
        for _ = 0 to Random.State.int random 4 do
          Bytes.set mutated (Random.State.int random length) (Char.chr (Random.State.int random 256))
        done;
        settle (Bytes.to_string mutated)
      done;
      for _ = 1 to 100 do
        let first = Random.State.int random length and second = Random.State.int random length in
        let low = min first second and high = max first second in
        settle (String.sub bytes 0 low ^ String.sub bytes high (length - high));
        settle (String.sub bytes 0 high ^ String.sub bytes low (length - low))
      done;
      check "the mutations include both refused images and ones that still decode" (fst !outcomes > 0 && snd !outcomes > 0));
  run "a theorem outside the signature cannot be recorded" (fun () ->
      refused_by_kernel "encoding a theorem over undeclared constants" "image: a theorem uses declarations outside the signature" (fun () -> Image.encode Signature.initial [hypothetical]));
  run "type and term roots round-trip without admitting a theorem" (fun () ->
      let term = make_conjunction (p, c) in
      let roots = Image.encode ~types:[type_of c] ~terms:[term] signature [definition] in
      let image = Image.decode roots in
      check "the roots are counted" (Image.types image = 1 && Image.terms image = 1);
      let before = Image.admitted () in
      check "the term is rebuilt exactly" (alpha_compare term (Image.term signature image 0) = 0);
      check "the type is rebuilt exactly" (type_equal (type_of c) (Image.type_ signature image 0));
      check "a root admits no theorem" (Image.admitted () = before);
      let other, _ = defined "c" falsity_term in
      refused_by_kernel "a term mentioning a redefined constant" "image: constant c no longer means what it meant" (fun () -> Image.term other (Image.decode roots) 0);
      refused_by_kernel "a term over undeclared constants cannot be recorded" "image: a term uses declarations outside the signature"
        (fun () -> Image.encode ~terms:[term] Signature.initial []));
  run "declarations replay in order with their fingerprints" (fun () ->
      let open Conversion in
      let open Logic in
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) in
      (* cc : prop specified from |- ?!x. x = T lifted to C, a type carved
         out by a predicate mentioning it, and a constant defined over both. *)
      let e = exists (make_exists (x, make_equation (x, truth_term))) truth_term (reflexive truth_term) in
      let both = make_conjunction (make_equation (x, truth_term), make_equation (y, truth_term)) in
      let a, b = conjunct_pair (assumption both) in
      let u = generalise_list [x; y] (discharge both (transitivity a (sym b))) in
      let declared, _ = new_specification Signature.initial "cc" (lift World.classical (uexists_intro e u)) in
      let cc = make_constant declared ("cc", []) in
      let declared, (_, range) = new_basic_type_definition declared ~type_name:"ct" ~rep_name:"ct_rep" ~parameters:[]
          (make_abstraction (x, make_equation (x, cc))) in
      let declared, d = new_basic_definition declared (make_equation (make_variable ("d", prop_type), make_negation cc)) in
      let bytes = Image.encode ~origin:Signature.initial declared [d; range] in
      let image = Image.decode bytes in
      check "every declaration is recorded" (Image.declarations image = 3);
      let replayed = Image.declare authority Signature.initial image in
      check "the replay declares the names"
        (Signature.declared_since ~origin:Signature.initial replayed = Signature.declared_since ~origin:Signature.initial declared);
      check "the specified constant keeps its support"
        (World.equal (grade (Option.get (Kernel.definition replayed "cc"))) World.classical);
      check "theorems over the replayed declarations are admitted"
        (same_statement d (Image.theorem authority replayed image 0) && same_statement range (Image.theorem authority replayed image 1));
      refused_by_kernel "a replay over a signature already declaring a name" "new_specification: constant cc is already declared"
        (fun () -> Image.declare authority declared (Image.decode bytes));
      let other, _ = defined "c" falsity_term in
      let image = Image.decode bytes in
      let extended = Image.declare authority other image in
      check "a replay into an unrelated extension succeeds"
        (Signature.admits extended (Image.theorem authority extended image 0)));
  run "a replayed constant keeps the axioms its unique existence used" (fun () ->
      let open Conversion in
      let open Logic in
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) in
      let e = exists (make_exists (x, make_equation (x, truth_term))) truth_term (reflexive truth_term) in
      let both = make_conjunction (make_equation (x, truth_term), make_equation (y, truth_term)) in
      let a, b = conjunct_pair (assumption both) in
      let u = generalise_list [x; y] (discharge both (transitivity a (sym b))) in
      let unique = uexists_intro e u in
      let eta = Option.get (axiom Signature.initial "eta_ax") in
      let witness = equality_modus_ponens (deduction_antisymmetry eta unique) eta in
      let declared, _ = new_specification Signature.initial "via_eta" witness in
      let original = Kernel.reflexivity (make_constant declared ("via_eta", [])) in
      check "a fresh theorem over the original constant reports the axiom" (List.mem "eta_ax" (axiom_dependencies original));
      let replayed = Image.declare authority Signature.initial (Image.decode (Image.encode ~origin:Signature.initial declared [])) in
      check "a fresh theorem over the replayed constant reports it too"
        (List.mem "eta_ax" (axiom_dependencies (Kernel.reflexivity (make_constant replayed ("via_eta", [])))));
      (* A basic definition over via_eta records the axiom as its only use;
         it is replayed as a basic definition, so that a theorem over it has
         the certificate it had. *)
      let defined, _ = new_basic_definition declared
          (make_equation (make_variable ("over_eta", prop_type), make_constant declared ("via_eta", []))) in
      let over = Kernel.reflexivity (make_constant defined ("over_eta", [])) in
      let bytes = Image.encode ~origin:Signature.initial defined [over] in
      let image = Image.decode bytes in
      let before = Image.admitted () in
      let replayed = Image.declare authority Signature.initial image in
      check "only the specification is admitted" (Image.admitted () = before + 1);
      let admitted = Image.theorem authority replayed image 0 in
      check "a theorem over the replayed definition is recorded as the original was"
        (String.equal (Image.encode replayed [admitted]) (Image.encode defined [over])
         && axiom_dependencies admitted = axiom_dependencies over);
      let forgetful = Raw.with_declared 1 (function
          | Raw.Constant (name, predicate, support, _, print) -> Raw.Constant (name, predicate, support, [], print)
          | Type _ as declared -> declared) (Raw.parse bytes) in
      refused_by_kernel "a definition whose record lost the axiom its body uses"
        "image: the replayed definition of over_eta does not depend on its recorded uses"
        (fun () -> Image.declare authority Signature.initial (Image.decode (Raw.unparse forgetful))));
  run "a theorem over replayed definitions has the certificate it had" (fun () ->
      (* d is λq. q and e is T ∧ T, both basic definitions; [d p = d p] is
         proved through a statement mentioning e, so its certificate holds
         e, T and ∧ beyond what it states. *)
      let q = make_variable ("q", prop_type) in
      let declared, _ = new_basic_definition Signature.initial
          (make_equation (make_variable ("d", make_type Signature.initial ("fun", [prop_type; prop_type])),
                          make_abstraction (q, q))) in
      let declared, _ = new_basic_definition declared
          (make_equation (make_variable ("e", prop_type), make_conjunction (truth_term, truth_term))) in
      let applied = make_application (make_constant declared ("d", []), p) in
      let through = Conversion.beta_conversion (make_application (make_abstraction (q, applied), make_constant declared ("e", []))) in
      let detour = Kernel.transitivity (Conversion.sym through) through in
      let image = Image.decode (Image.encode ~origin:Signature.initial declared [detour]) in
      let before = Image.admitted () in
      let replayed = Image.declare authority Signature.initial image in
      check "replaying basic definitions admits nothing" (Image.admitted () = before);
      let admitted = Image.theorem authority replayed image 0 in
      check "the admitted theorem is recorded as the checked one was"
        (String.equal (Image.encode replayed [admitted]) (Image.encode declared [detour])));
  run "an axiom a proof used without stating it survives the round trip" (fun () ->
      let open Conversion in
      let open Logic in
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) in
      let e = exists (make_exists (x, make_equation (x, truth_term))) truth_term (reflexive truth_term) in
      let both = make_conjunction (make_equation (x, truth_term), make_equation (y, truth_term)) in
      let a, b = conjunct_pair (assumption both) in
      let unique = uexists_intro e (generalise_list [x; y] (discharge both (transitivity a (sym b)))) in
      (* ⊢ ∃! x. x = T, through η, which the statement does not mention. *)
      let hidden = equality_modus_ponens (deduction_antisymmetry (Option.get (axiom Signature.initial "eta_ax")) unique)
          (Option.get (axiom Signature.initial "eta_ax")) in
      check "the theorem depends on the axiom it does not state" (List.mem "eta_ax" (axiom_dependencies hidden));
      let image = Image.decode (Image.encode Signature.initial [hidden]) in
      let admitted = Image.theorem authority Signature.initial image 0 in
      check "the admitted theorem reports the axiom" (axiom_dependencies admitted = axiom_dependencies hidden);
      check "and is recorded as the checked one was"
        (String.equal (Image.encode Signature.initial [admitted]) (Image.encode Signature.initial [hidden])));
  run "a crafted theorem is refused with the condition it breaks" (fun () ->
      let raw = Raw.parse bytes in
      check "the bytes read back as written" (Raw.unparse raw = bytes);
      let admit crafted index () = Image.theorem authority signature (Image.decode (Raw.unparse crafted)) index in
      (* Theorem 1 is p; p ∧ c ⊢ p ∧ c; its hypothesis applies (∧ p) to c. *)
      let conjunction = List.hd (List.nth raw.theorems 1).hyps in
      let operator = List.nth (List.nth raw.terms conjunction) 1 in
      let craft change = Raw.with_theorem 1 change raw in
      refused_by_kernel "a hypothesis that is no proposition" "image: a hypothesis is not a proposition"
        (admit (craft (fun theorem -> {theorem with hyps = [operator]})) 1);
      refused_by_kernel "a conclusion that is no proposition" "image: a conclusion is not a proposition"
        (admit (craft (fun theorem -> {theorem with c = operator})) 1);
      refused_by_kernel "a hypothesis outside the context" "image: a hypothesis is not over the theorem's context"
        (admit (craft (fun theorem -> {theorem with context = []})) 1);
      refused_by_kernel "a conclusion outside the context" "image: a conclusion is not over the theorem's context"
        (admit (craft (fun theorem -> {theorem with context = []; hyps = []})) 1);
      refused_by_kernel "a context entry that is no variable" "image: a context entry is not a variable"
        (admit (craft (fun theorem -> {theorem with context = [conjunction]})) 1);
      (* Theorem 0, the definition of c, is intuitionistic; theorem 4, the
         choice schema, uses the choice axiom. *)
      let intuitionistic = (List.nth raw.theorems 0).grade in
      refused_by_kernel "a grade below what the theorem uses" "image: a grade lies below the theorem's support"
        (admit (Raw.with_theorem 4 (fun theorem -> {theorem with grade = intuitionistic}) raw) 4);
      check "the uncrafted theorems are admitted" (same_theorem hypothetical (admit raw 1 ())));
  run "a crafted declaration is refused with the condition it breaks" (fun () ->
      let open Conversion in
      let open Logic in
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) in
      (* ⊢ ∃! x. x = value *)
      let unique_equal value =
        let e = exists (make_exists (x, make_equation (x, value))) value (reflexive value) in
        let both = make_conjunction (make_equation (x, value), make_equation (y, value)) in
        let a, b = conjunct_pair (assumption both) in
        uexists_intro e (generalise_list [x; y] (discharge both (transitivity a (sym b)))) in
      (* cc is specified at classical support, and dd from cc, so that dd's
         predicate itself has classical support. *)
      let declared, _ = new_specification Signature.initial "cc" (lift World.classical (unique_equal truth_term)) in
      let declared, _ = new_specification declared "dd" (unique_equal (make_constant declared ("cc", []))) in
      let crafted_bytes = Image.encode ~origin:Signature.initial declared [] in
      let raw = Raw.parse crafted_bytes in
      check "the bytes read back as written" (Raw.unparse raw = crafted_bytes);
      let replay crafted () = Image.declare authority Signature.initial (Image.decode (Raw.unparse crafted)) in
      let intuitionistic = (List.nth (Raw.parse bytes).theorems 0).grade in
      let craft change = Raw.with_declared 1 (function
          | Raw.Constant (name, predicate, support, uses, print) -> change name predicate support uses print
          | Raw.Type _ as declared -> declared) raw in
      refused_by_kernel "a support below what the declaration used"
        "image: the recorded support of dd lies below what it depends on"
        (replay (craft (fun name predicate _ uses print -> Raw.Constant (name, predicate, intuitionistic, uses, print))));
      refused_by_kernel "a declaration whose replay has another fingerprint"
        "image: the replayed declaration of dd does not have its recorded fingerprint"
        (replay (craft (fun name predicate support uses print ->
             Raw.Constant (name, predicate, support, uses, String.map (fun c -> Char.chr (Char.code c lxor 1)) print))));
      (* The predicate's body, an application, in place of the abstraction. *)
      let body predicate = List.nth (List.nth raw.terms predicate) 2 in
      refused_by_kernel "a predicate that is no abstraction" "image: the recorded predicate of dd is not an abstraction"
        (replay (craft (fun name predicate support uses print -> Raw.Constant (name, body predicate, support, uses, print))));
      (* The predicate is λx. x = cc. Appended entries refer only to earlier
         ones, as the format requires, so the crafted image still decodes. *)
      let appended entries = {raw with terms = raw.terms @ entries} in
      let with_predicate crafted index =
        Raw.with_declared 1 (function
            | Raw.Constant (name, _, support, uses, print) -> Raw.Constant (name, index, support, uses, print)
            | Raw.Type _ as declared -> declared) crafted in
      let predicate = match List.nth raw.declared 1 with
        | Raw.Constant (_, predicate, _, _, _) -> predicate
        | Raw.Type _ -> invalid_arg "dd is a constant" in
      let bound = List.nth (List.nth raw.terms predicate) 1 in
      let next = List.length raw.terms in
      (* λx. (=) x, whose body is a function and not a proposition. *)
      let operator = List.nth (List.nth raw.terms (body predicate)) 1 in
      refused_by_kernel "a predicate whose body is no proposition" "image: the recorded predicate of dd is not a predicate"
        (replay (with_predicate (appended [[3; bound; operator]]) next));
      (* λz. x = cc, in which x is free. *)
      let bound_type = List.nth (List.nth raw.terms bound) 2 in
      let fresh = {(appended [[0; List.length raw.strings; bound_type]; [3; next; body predicate]]) with
                   strings = raw.strings @ ["z"]} in
      refused_by_kernel "a predicate with a free variable" "image: the recorded predicate of dd has free variables"
        (replay (with_predicate fresh (next + 1)));
      check "the uncrafted declarations replay"
        (Signature.declared_since ~origin:Signature.initial (replay raw ())
         = Signature.declared_since ~origin:Signature.initial declared));
  run "theorems derived apart are recorded alike, unless their grade or certificate tells them apart" (fun () ->
      let first = Kernel.reflexivity c and second = Kernel.reflexivity c in
      check "two derivations of one theorem are distinct values" (first != second);
      check "and are recorded alike" (Image.recorded_alike first second);
      check "a different grade is recorded apart" (not (Image.recorded_alike first classical));
      let conjunction = make_conjunction (truth_term, truth_term) in
      let direct = Kernel.reflexivity conjunction in
      let detour = Kernel.transitivity (Conversion.sym definition) definition in
      check "a statement proved through a declaration it does not mention is recorded apart"
        (term_equal (conclusion detour) (conclusion direct) && World.equal (grade detour) (grade direct)
         && not (Image.recorded_alike detour direct));
      let q = make_variable ("q", prop_type) in
      let wider = Kernel.assume ~context:(Context.of_terms [p; q]) (make_conjunction (p, c)) in
      check "as is one over another context"
        (term_equal (conclusion wider) (conclusion hypothetical) && not (Image.recorded_alike wider hypothetical)));
  run "a theorem sharing batch preserves exact evidence past its memo limit" (fun () ->
      let share = Kernel.make_sharer () in
      let before = share hypothetical in
      let same left right =
        Image.recorded_alike left right
        && axiom_dependencies left = axiom_dependencies right
        && Signature.admits signature right in
      check "the batch preserves a theorem with hypotheses" (same hypothetical before);
      for i = 1 to 9000 do
        let p = make_variable (Printf.sprintf "sharing_batch_%d" i, prop_type) in
        ignore (share (Kernel.reflexivity p))
      done;
      let originals = [classical; hypothetical; Kernel.reflexivity c] in
      let shared = List.map share originals in
      check "the batch preserves sequents, grades and exact certificates after rollover"
        (List.for_all2 same originals shared);
      check "the re-presented theorems have identical image bytes"
        (String.equal (Image.encode signature originals) (Image.encode signature shared));
      let _, other_definition = defined "c" (make_conjunction (truth_term, truth_term)) in
      let other = share other_definition in
      check "distinct nominal declarations are not combined by the batch"
        (Image.recorded_alike other_definition other && not (Signature.admits signature other)));
  run "sharers on separate domains meet at one canonical node for each structure" (fun () ->
      let build () =
        (* Each domain builds its own copy of the same structure, so that only interning can unite them. *)
        let x = make_variable ("interned_x", prop_type) and y = make_variable ("interned_y", prop_type) in
        List.fold_left (fun term _ -> make_conjunction (term, make_disjunction (x, y))) (make_implication (x, y)) (List.init 200 Fun.id) in
      let work () =
        let share = Kernel.make_sharer () in
        let shared = List.init 50 (fun _ -> share (Kernel.reflexivity (build ()))) in
        List.map conclusion shared in
      let domains = List.init 4 (fun _ -> Domain.spawn work) in
      let results = List.map Domain.join domains in
      let reference = List.hd (List.hd results) in
      check "every conclusion, on every domain, is physically the one canonical node"
        (List.for_all (List.for_all (fun conclusion -> conclusion == reference)) results);
      check "and it is the structure that was built" (term_equal reference (conclusion (Kernel.reflexivity (build ())))));
  run "terms read back from an image record their free variables as when built" (fun () ->
      let open Random_terms in
      let state = random_state [| 2026; 12; 28 |] in
      let wide = Array.init 12 (fun index -> make_variable ("w" ^ string_of_int index, prop_type)) in
      let wide_term () =
        let drawn = List.init (1 + Random.State.int state 13) (fun _ -> wide.(Random.State.int state 12)) in
        List.fold_left (fun body variable -> if Random.State.int state 3 = 0 then make_abstraction (variable, body) else body)
          (Syntax.make_conjunctions drawn) drawn in
      let terms = List.init 200 (fun _ -> term state (1 + Random.State.int state 5) prop_type)
                  @ List.init 200 (fun _ -> wide_term ()) in
      let theorems = List.map (fun tm -> Kernel.reflexivity tm) terms in
      let image = Image.decode (Image.encode Signature.initial theorems) in
      let admitted = List.init (List.length theorems) (Image.theorem authority Signature.initial image) in
      check "every admitted conclusion agrees with the reference" (List.for_all (fun th -> summary_agrees (conclusion th)) admitted));
  run "the authority to admit stored theorems is claimed once" (fun () ->
      fails_with "a second claim" "image: the authority to admit stored theorems is already held" Image.claim);
  run "disabling images refuses every later admission" (fun () ->
      Image.disable ();
      check "images report themselves disabled" (Image.disabled ());
      refused_by_kernel "an admission after disabling" "image: theory images are disabled in this process" (fun () -> Image.theorem authority signature (Image.decode bytes) 0));
  finish ()
