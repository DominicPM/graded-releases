(** Discrimination nets: an index of patterns by their shape, which answers
    a term with the patterns that might match it, leaving out most that
    cannot, without matching any.

    A pattern is read as a {!path}: its subterms in preorder, each an
    application's head with the number of its arguments, a constant by its
    declaration and a variable by its name, except where the caller says a
    subterm may match anything, which is then one wildcard, its own
    subterms unread.  Types are not read.  A term is answered by walking the
    net along its own subterms: a wildcard of a path passes over a whole
    subterm of the term, and a subterm of the term the caller calls wild,
    one that matching may meet in a way its shape does not show, passes
    over a whole subterm of every path.

    The answer is conservative: every pattern that matches the term is in
    it, provided the caller's wildcards cover every place where matching
    looks past syntax, and the term's wild subterms every place where a
    pattern's shape cannot rule a match out.  Patterns come back in the
    order they were given. *)

type path
(** A pattern read as the walk through the net that leads to it. *)

val path : star:(root:bool -> Kernel.term -> bool) -> Kernel.term -> path
(** The path of a pattern.  [star ~root t] says that the subterm [t] may
    match anything, so it is a wildcard; [root] is set for the pattern
    itself.  An abstraction, and an application whose head is one, is
    always a wildcard. *)

type 'a t
(** A net of patterns, each with a value. *)

val build : (path * 'a) list -> 'a t
(** The net of the given patterns, which keeps their order. *)

val prepend : 'a t -> path -> 'a -> 'a t
(** The net with one more pattern, ordered before all the others: the net
    {!build} gives of the longer list.  The given net is unchanged, and
    shares all but the nodes on the new path. *)

val remove : 'a t -> path -> ('a -> bool) -> 'a t
(** The net without the patterns at [path] whose values the predicate
    accepts, the others keeping their order: the net {!build} gives of the
    list without them, when those are all the patterns of that path it
    accepts.  The given net is unchanged. *)

val candidates : wild:(Kernel.term -> bool) -> 'a t -> Kernel.term -> 'a list
(** The values of the patterns that might match the term, in the order
    the patterns were given.  [wild t] says that the subterm [t] of the
    term may be met by any pattern subterm; an abstraction, and an
    application whose head is one, always may. *)
