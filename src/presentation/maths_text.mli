(** Readable text for mathematical labels outside the typeset page. *)
val of_tex : string -> string
(** A compact Unicode rendering of common mathematical TeX, without TeX
    delimiters or recognised commands. Semantic modifiers remain explicit. A
    command it does not know, with its braced arguments, and an environment,
    from its [\begin] to its [\end], remain as written while the rest of the
    formula is rendered; excessively nested input remains literal whole. Used
    for descriptions and search, not as a replacement for MathJax's
    structured accessible mathematics. *)
