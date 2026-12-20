(** Rewriting with equations, and the uses of matching that instantiate
    theorems.  Nothing here is trusted.  Rewriting to a fixed point shares
    an optional request control's cancellation and work limits. *)

open Kernel

(** {1 Rewriting} *)

(** Rewrite a term once, at the top, with an equation [⊢ ∀xs. l = r],
    matching [l] up to eta; the result's left side is the term itself. *)
val top_rewrite_conversion : thm -> Conversion.conversion

(** [top_rewrite th tm] rewrites [tm] at the top as
    {!top_rewrite_conversion} does, or is [None] when the left side of [th]
    does not match [tm]; any other failure propagates. *)
val top_rewrite : thm -> term -> thm option

(** The rewrite rules of a theorem: its equations and conjuncts, with
    [p = ⊥] for a negation [¬p] and [p = ⊤] for any other conclusion [p]. *)
val make_rewrites : thm -> thm list

(** Constructive rewrites for reflexivity, the truth values, idempotent
    conjunction and disjunction, an implication
    of [⊥] and an equation with [⊥] as a negation, and vacuous quantifiers,
    all at [I]. *)
val basic_rewrites : thm list

(** Rewrite to a fixed point with the given theorems only. *)
val pure_rewrite_conversion : ?control:Search_control.t -> thm list -> Conversion.conversion

(** Rewrite to a fixed point with the given theorems and {!basic_rewrites}, also
    beta-reducing and applying the one-point rule
    {!exists_equation_conversion}. *)
val rewrite_conversion : ?control:Search_control.t -> thm list -> Conversion.conversion

(** [rewrite_conversion_from ths first] rewrites as [rewrite_conversion (first
    @ ths)] does, the rules of [first] tried before those of [ths]. Applied to
    [ths] alone it indexes them once, so that rewriting many terms, each with
    rules of its own such as a goal's assumptions, does not index [ths] again
    for each. *)
val rewrite_conversion_from : ?control:Search_control.t -> thm list -> thm list -> Conversion.conversion

(** Rewrite the conclusion of a theorem with the given theorems only. *)
val pure_rewrite_rule : thm list -> thm -> thm

(** Rewrite the conclusion of a theorem as {!rewrite_conversion} does. *)
val rewrite_rule : thm list -> thm -> thm

(** {1 Dictionaries} *)

(** [⊢ t = t'] with [t'] canonical by
    {!Dictionary_matching.canonical_dictionaries_conversion} and then rewritten
    by the recorded equations to a fixed point: dictionaries reduced to the
    instances' own operations.  A coercion of an instance no recorded
    equation reduces is reduced by the instance's own superclass equation,
    {!Dictionary_matching.instance_equations}. *)
val normalise_dictionaries_conversion : Dictionary_matching.dictionaries -> Conversion.conversion

(** [⊢ t = t'] with [t'] canonical by
    {!Dictionary_matching.canonical_dictionaries_conversion} and then every
    superclass coercion of an instance's dictionary rewritten by the recorded
    equations to the dictionary it is, the instance's context open or closed:
    rat's preorder reached through its Archimedean ring and through its own
    instance is then written the same way, while the operations are left as they
    are, so a class-generic law still meets them.  A coercion no recorded
    equation reduces is reduced by the instance's own superclass equation,
    {!Dictionary_matching.instance_equations}.  This is the form a search
    that matches terms syntactically compares them in. *)
val ground_dictionaries_conversion : Dictionary_matching.dictionaries -> Conversion.conversion

(** [⊢ a = b] for two terms that are the same up to eta once both have
    their dictionaries normalised by {!normalise_dictionaries_conversion}, and
    [None] for two that are not.  A match through a dictionary may meet a
    section of a class's operation, [(+) g], at an abstraction an instance
    writes, [λu. g + u]: the two are one term only up to both.  A caller
    comparing the same terms repeatedly may supply [normalise], a
    remembered {!normalise_dictionaries_conversion} at these dictionaries. *)
val dictionaries_equal : ?normalise:Conversion.conversion -> Dictionary_matching.dictionaries -> term -> term -> thm option

(** [dictionaries_bridge dictionaries target th] concludes [target] from
    [th], whose conclusion is the same up to eta and the dictionaries, as
    {!dictionaries_equal} compares them; it fails where they differ. *)
val dictionaries_bridge : Dictionary_matching.dictionaries -> term -> thm -> thm

(** {1 Instantiating theorems by matching} *)

(** The type variables of a theorem's hypotheses, which a match against it
    must leave fixed for the instance to rest on the same assumptions. *)
val hypothesis_types : thm -> simple_type list

(** A theorem with its type variables renamed apart from those of the
    terms, save those of its hypotheses, its context and the free variables
    of its conclusion, which are fixed: renaming them would make those
    variables others.  A type variable of the theorem sharing its name with
    one of the terms is a different one, and instantiating it must not
    capture the other. The type variables of [shared] are kept too: those
    the caller knows to be the terms' own, so that the theorem is about
    them. The terms are read once, when they are given, so
    [List.map (types_apart_from terms) theorems] reads them once for all
    the theorems. *)
val types_apart_from : ?shared:simple_type list -> term list -> thm -> thm

(** Instantiate a theorem so that the part of its conclusion selected by the
    function matches a term. *)
val part_match : (term -> term) -> thm -> term -> thm

(** From [⊢ ∀xs. a ⇒ b] and [⊢ a'] derive the matching instance of [b], with
    the variables that [a] does not determine universally quantified again.
    With [dictionaries], [a] may match [a'] through them, as {!Dictionary_matching.term_match}
    allows; the fact is then carried to [a] by normalising both, and the
    instance is left with its dictionaries as the elaborator writes them,
    by {!ground_dictionaries_conversion}, its operations unreduced. An [a]
    that does not match first-order but is a higher-order pattern, applying
    a variable to bound variables, is matched as {!Dictionary_matching.higher_match} does, and
    the instance beta-reduced, as rule application meets a premise. The
    redexes a first-order match leaves are reduced too, in the antecedent
    and, where the theorem has none of its own, in the consequent, unless
    the fact has redexes of its own, so that [P f ⇒ I (λx. f x) = c] met by
    [P (λt. g t)] concludes [I (λx. g x) = c].  The
    theorem's own type variables are renamed apart from those of the
    fact's statement first,
    by {!types_apart_from}, so that one sharing a name with the fact's is
    not taken for it; and the fact's own, those its hypotheses, context and
    free variables do not fix, apart from every type variable of the
    theorem's, except those the theorem's antecedent holds, at which the
    fact must meet it, so that a generic fact's type, as one standing only
    in a constant's type, is not taken for a type the theorem's context
    fixes, while a fact proved within a proof still meets an antecedent at
    the type that proof fixes.
    A fact that does not match as it stands, such as a class-generic law
    quantifying its dictionary, is matched with its outer universals as
    variables, or, where [a] is itself universal, with only the
    dictionaries it quantifies first, and those left in the result are
    quantified again; its dictionary variables, if it still does not
    match, are first settled at [a]'s dictionaries coerced to their
    classes, by
    {!Dictionary_matching.settlements}, as a generic fact applied to a goal
    has its dictionary settled at the goal's. Where none of those settles
    it, as where [a] is as generic as the fact and over a class that shares
    only an ancestor with the fact's, the dictionary variables of [scope]
    (none by default), those of an enclosing proof, are roots too, so that
    the fact is settled at a projection of the proof's dictionary and [a]'s
    dictionary is matched at another projection of it, the two routes to
    their shared ancestor agreeing by the coherence laws. A settled fact
    over a sort of several classes meets [a] without its coherence premises,
    which its dictionaries then satisfy. Settlement choices
    are tried lazily under [control], so exhaustion and cancellation
    propagate. *)
val match_mp : ?control:Search_control.t -> ?dictionaries:Dictionary_matching.dictionaries -> ?scope:term list -> thm -> thm -> thm
