(** Hints that an import binds an alias, as [open import M as Short] binds
    [Short], that the theory does not use. *)

val hints : Theory_syntax.t -> shortened:Diagnostic.t list -> Diagnostic.t list
(** An [import.unused_alias] hint, of information severity, at each alias an
    import of the document binds that nothing else in the document writes,
    or that only names the [shortened] hints write at their shortest
    without it would write. The alias is used where it qualifies a name, as
    [Short.x], or where it stands as a word of its own outside comments and
    documentation, as [open Short] does; a qualified use is sought in the
    whole text, documentation, strings and embedded OCaml included, so that
    a link or an antiquotation through the alias counts. That is all an
    alias does: lookup expands it only in a name that begins with it
    ({!Namespace.lookup}), and opening the theory, not the alias, makes its
    notation visible. The search reads spellings, not what they resolve to,
    so it may find a use where a name beginning with the alias names
    something else, and then keeps the hint back, but never hints an alias
    that the theory reads.

    [shortened] are the theory's [name.shorter] hints. A use of the alias
    within one whose fix writes a spelling that does not begin with the
    alias is one that fix removes: an alias whose every use is such is
    hinted too, and its fix makes those fixes with its own, so that it
    applies alone. The hint lies on the alias and the [as] before it, which
    an editor fades, and its fix removes them.

    An import of a prelude theory in a theory outside the prelude is not
    hinted: there an alias is what the import is for, since the prelude
    supplies the theory itself, and the style rules require one. *)
