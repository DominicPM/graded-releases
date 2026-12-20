[@@@warning "+4"]

(** A small text renderer for labels, not a TeX evaluator. *)
let symbols = [
  "alpha", "α"; "beta", "β"; "gamma", "γ"; "delta", "δ"; "epsilon", "ε";
  "varepsilon", "ε"; "zeta", "ζ"; "eta", "η"; "theta", "θ"; "lambda", "λ";
  "mu", "μ"; "nu", "ν"; "xi", "ξ"; "pi", "π"; "rho", "ρ"; "sigma", "σ";
  "tau", "τ"; "phi", "φ"; "varphi", "φ"; "chi", "χ"; "psi", "ψ"; "omega", "ω";
  "Gamma", "Γ"; "Delta", "Δ"; "Theta", "Θ"; "Lambda", "Λ"; "Pi", "Π";
  "Sigma", "Σ"; "Phi", "Φ"; "Psi", "Ψ"; "Omega", "Ω";
  "infty", "∞"; "partial", "∂"; "nabla", "∇"; "sum", "∑"; "prod", "∏";
  "int", "∫"; "iint", "∬"; "oint", "∮"; "cdot", " · "; "times", " × ";
  "circ", " ∘ "; "pm", " ± "; "mp", " ∓ "; "le", " ≤ "; "leq", " ≤ ";
  "ge", " ≥ "; "geq", " ≥ "; "ne", " ≠ "; "neq", " ≠ "; "equiv", " ≡ ";
  "approx", " ≈ "; "sim", " ∼ "; "in", " ∈ "; "notin", " ∉ ";
  "subset", " ⊂ "; "subseteq", " ⊆ "; "supset", " ⊃ "; "supseteq", " ⊇ ";
  "cup", " ∪ "; "cap", " ∩ "; "emptyset", "∅"; "varnothing", "∅";
  "forall", "∀"; "exists", "∃"; "neg", "¬"; "land", " ∧ "; "lor", " ∨ ";
  "to", " → "; "rightarrow", " → "; "mapsto", " ↦ "; "Rightarrow", " ⇒ ";
  "Longrightarrow", " ⇒ "; "Leftrightarrow", " ⇔ "; "iff", " ⇔ ";
  "langle", "⟨"; "rangle", "⟩"; "lvert", "|"; "rvert", "|";
  "lVert", "‖"; "rVert", "‖"; "Vert", "‖"; "vert", "|";
  "ldots", "…"; "cdots", "⋯"; "dots", "…"; "vdots", "⋮";
  "top", "⊤"; "bot", "⊥"; "perp", "⊥"; "ell", "ℓ";
  "kappa", "κ"; "iota", "ι"; "upsilon", "υ"; "vartheta", "ϑ"; "varrho", "ϱ";
  "varsigma", "ς"; "varkappa", "ϰ"; "varpi", "ϖ"; "Xi", "Ξ"; "Upsilon", "Υ";
  "aleph", "ℵ"; "hbar", "ℏ"; "imath", "ı"; "jmath", "ȷ"; "wp", "℘";
  "Re", "ℜ"; "Im", "ℑ"; "prime", "′"; "dagger", "†"; "ddagger", "‡";
  "star", "⋆"; "ast", "∗"; "bullet", "•"; "diamond", "⋄"; "angle", "∠";
  "triangle", "△"; "square", "□"; "Box", "□"; "Diamond", "◇"; "ddots", "⋱";
  "setminus", " ∖ "; "backslash", "\\"; "mid", " | "; "nmid", " ∤ ";
  "parallel", " ∥ "; "wedge", " ∧ "; "vee", " ∨ "; "lnot", "¬";
  "oplus", " ⊕ "; "ominus", " ⊖ "; "otimes", " ⊗ "; "odot", " ⊙ ";
  "uplus", " ⊎ "; "sqcup", " ⊔ "; "sqcap", " ⊓ "; "div", " ÷ ";
  "bigcup", "⋃"; "bigcap", "⋂"; "bigoplus", "⨁"; "bigotimes", "⨂";
  "bigsqcup", "⨆"; "bigvee", "⋁"; "bigwedge", "⋀"; "coprod", "∐";
  "cong", " ≅ "; "simeq", " ≃ "; "propto", " ∝ "; "asymp", " ≍ ";
  "doteq", " ≐ "; "coloneqq", " ≔ "; "triangleq", " ≜ "; "ll", " ≪ "; "gg", " ≫ ";
  "lt", " < "; "gt", " > "; "nless", " ≮ "; "ngtr", " ≯ "; "nleq", " ≰ "; "ngeq", " ≱ ";
  "prec", " ≺ "; "succ", " ≻ "; "preceq", " ⪯ "; "succeq", " ⪰ ";
  "subsetneq", " ⊊ "; "supsetneq", " ⊋ "; "nsubseteq", " ⊈ ";
  "sqsubseteq", " ⊑ "; "sqsupseteq", " ⊒ "; "ni", " ∋ ";
  "vdash", " ⊢ "; "dashv", " ⊣ "; "models", " ⊨ "; "Vdash", " ⊩ ";
  "lhd", " ◁ "; "rhd", " ▷ "; "unlhd", " ⊴ "; "unrhd", " ⊵ ";
  "leftarrow", " ← "; "gets", " ← "; "longrightarrow", " ⟶ "; "longleftarrow", " ⟵ ";
  "leftrightarrow", " ↔ "; "Leftarrow", " ⇐ "; "Longleftarrow", " ⇐ ";
  "Longleftrightarrow", " ⇔ "; "longmapsto", " ↦ "; "hookrightarrow", " ↪ ";
  "twoheadrightarrow", " ↠ "; "rightharpoonup", " ⇀ "; "rightleftharpoons", " ⇌ ";
  "uparrow", "↑"; "downarrow", "↓"; "nearrow", "↗"; "searrow", "↘";
  "implies", " ⇒ "; "impliedby", " ⇐ "; "colon", ": "; "vartriangleleft", " ⊲ ";
  "lfloor", "⌊"; "rfloor", "⌋"; "lceil", "⌈"; "rceil", "⌉";
  "lbrace", "{"; "rbrace", "}"; "lbrack", "["; "rbrack", "]";
  "nexists", "∄"; "complement", "∁"; "surd", "√"; "flat", "♭"; "sharp", "♯";
]

(* Operators written upright by name, such as [\max] and [\gcd]. *)
let operators = [
  "max"; "min"; "sup"; "inf"; "lim"; "limsup"; "liminf"; "log"; "ln"; "lg"; "exp";
  "sin"; "cos"; "tan"; "cot"; "sec"; "csc"; "arcsin"; "arccos"; "arctan";
  "sinh"; "cosh"; "tanh"; "coth"; "det"; "dim"; "ker"; "deg"; "gcd"; "arg";
  "hom"; "Pr"; "mod"; "bmod";
]

(* The letters a TeX alphabet command renders, where Unicode has them. *)
let alphabet first_capital first_small exceptions letter =
  let shifted base offset =
    let code = base + offset in
    let buffer = Buffer.create 4 in
    Buffer.add_utf_8_uchar buffer (Uchar.of_int code);
    Buffer.contents buffer in
  match List.assoc_opt letter exceptions with
  | Some symbol -> Some symbol
  | None -> match letter with
    | 'A'..'Z' -> Some (shifted first_capital (Char.code letter - Char.code 'A'))
    | 'a'..'z' -> Option.map (fun base -> shifted base (Char.code letter - Char.code 'a')) first_small
    | _ -> None

let blackboard = alphabet 0x1D538 (Some 0x1D552)
    ['C', "ℂ"; 'H', "ℍ"; 'N', "ℕ"; 'P', "ℙ"; 'Q', "ℚ"; 'R', "ℝ"; 'Z', "ℤ"]
let calligraphic = alphabet 0x1D49C None
    ['B', "ℬ"; 'E', "ℰ"; 'F', "ℱ"; 'H', "ℋ"; 'I', "ℐ"; 'L', "ℒ"; 'M', "ℳ"; 'R', "ℛ"]
let fraktur = alphabet 0x1D504 (Some 0x1D51E)
    ['C', "ℭ"; 'H', "ℌ"; 'I', "ℑ"; 'R', "ℜ"; 'Z', "ℨ"]

let of_tex text =
  let exception Too_deep in
  let length = String.length text and position = ref 0 and depth = ref 0 in
  let enter () = incr depth; if !depth > 64 then raise Too_deep in
  let leave () = decr depth in
  let rec skip_space () =
    if !position < length && String.contains " \n\t\r" text.[!position]
    then (incr position; skip_space ()) in
  let rec sequence closing =
    enter ();
    let buffer = Buffer.create 32 in
    while !position < length && (match closing with None -> true | Some character -> text.[!position] <> character) do
      Buffer.add_string buffer (atom ())
    done;
    if closing <> None && !position < length then incr position;
    leave ();
    Buffer.contents buffer
  and argument () =
    enter (); skip_space (); let value = atom () in leave (); value
  and atom () =
    if !position >= length then "" else
    let character = text.[!position] in incr position;
    match character with
    | '{' -> sequence (Some '}')
    | '}' | '$' -> ""
    | '~' -> " "
    | '^' | '_' ->
        let value = argument () in
        String.make 1 character ^ (if String.length value > 1 then "(" ^ value ^ ")" else value)
    | '\\' -> command ()
    | character when Char.code character >= 128 ->
        let start = !position - 1 in
        while !position < length && Char.code text.[!position] land 0xc0 = 0x80 do incr position done;
        String.sub text start (!position - start)
    | character -> String.make 1 character
  and command () =
    let start = !position in
    while !position < length && (match text.[!position] with 'a'..'z' | 'A'..'Z' -> true | _ -> false) do incr position done;
    if start = !position then
      if !position >= length then "" else
      let escaped = text.[!position] in incr position;
      if String.contains ",;:! \\" escaped then " " else String.make 1 escaped
    else
      let name = String.sub text start (!position - start) in
      match name with
      | "frac" | "dfrac" | "tfrac" ->
          let numerator = argument () in let denominator = argument () in
          "(" ^ numerator ^ ")/(" ^ denominator ^ ")"
      | "sqrt" ->
          skip_space ();
          let index = if !position < length && text.[!position] = '['
            then (incr position; Some (sequence (Some ']'))) else None in
          let radicand = argument () in
          (match index with None -> "√(" ^ radicand ^ ")"
           | Some index -> "root(" ^ index ^ ", " ^ radicand ^ ")")
      | "operatorname" ->
          if !position < length && text.[!position] = '*' then incr position;
          argument ()
      | "text" | "textrm" | "textnormal" | "textit" | "textsf" | "mathrm" | "mathit" | "mbox" -> argument ()
      | "pmod" -> " (mod " ^ argument () ^ ")"
      | "binom" | "dbinom" | "tbinom" ->
          let top = argument () in let bottom = argument () in
          "binom(" ^ top ^ ", " ^ bottom ^ ")"
      | "overline" | "underline" | "bar" | "hat" | "widehat" | "tilde" | "widetilde"
      | "vec" | "dot" | "ddot" | "overbrace" | "underbrace" | "overrightarrow"
      | "overleftarrow" | "mathbf" | "boldsymbol" | "mathsf" -> name ^ "(" ^ argument () ^ ")"
      | "mathbb" | "mathcal" | "mathfrak" ->
          let letters = match name with "mathbb" -> blackboard | "mathcal" -> calligraphic | _ -> fraktur in
          let value = argument () in
          (match String.length value with
           | 1 -> Option.value ~default:(name ^ "(" ^ value ^ ")") (letters value.[0])
           | _ -> name ^ "(" ^ value ^ ")")
      | "left" | "right" | "middle" | "big" | "Big" | "bigg" | "Bigg" | "bigl" | "bigr" | "Bigl" | "Bigr"
      | "biggl" | "biggr" | "Biggl" | "Biggr" | "limits" | "nolimits"
      | "displaystyle" | "textstyle" | "scriptstyle" -> ""
      | "quad" | "qquad" | "enspace" | "thinspace" | "medspace" | "thickspace" -> " "
      | "begin" -> environment start
      | other when List.mem other operators ->
          skip_space ();
          (* Apart from a letter or command that follows, as in [\log x]. *)
          let apart = !position < length && (match text.[!position] with 'a'..'z' | 'A'..'Z' | '\\' -> true | _ -> false) in
          if apart then other ^ " " else other
      | other -> (match List.assoc_opt other symbols with
          | Some symbol -> symbol
          | None -> literal start)
  (* An environment, such as a matrix, is kept as written, from its
     [\begin] to its [\end]. *)
  and environment start =
    let name = argument () in
    let closing = "\\end{" ^ name ^ "}" in
    let stop = match Graded.Text.find ~from:!position text closing with
      | Some index -> index + String.length closing
      | None -> length in
    position := stop;
    String.sub text (start - 1) (stop - start + 1)
  (* A command this renderer does not know is kept as written, with its
     braced arguments, and the rest of the formula is rendered around it. *)
  and literal start =
    let rec arguments () =
      if !position < length && text.[!position] = '{' then begin
        incr position;
        let depth = ref 1 in
        while !position < length && !depth > 0 do
          (match text.[!position] with '{' -> incr depth | '}' -> decr depth | _ -> ());
          incr position
        done;
        arguments ()
      end in
    arguments ();
    String.sub text (start - 1) (!position - start + 1)
  in
  (* A relation's own spacing and the source's are one space. *)
  let squeeze rendered =
    String.split_on_char ' ' rendered |> List.filter (( <> ) "") |> String.concat " " in
  try squeeze (sequence None) with Too_deep -> text
