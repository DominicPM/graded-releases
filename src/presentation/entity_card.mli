(** The popup a declaration shows when a link to it is hovered: its
    signature, displayed in the scope of the theory that declares it and
    itself highlighted and linked, where it is declared, and the summary
    sentence of its documentation, and the tags of the declaration.

    A theory's own declarations have their cards written in that theory's
    job, from its own source, in one asset with the declarations its page
    holds. What a page links that no theory owns, such as what the logic or
    an interpretation supplies, is noted as the page is written and has its
    card written once every page is: there are few such declarations, and
    no cards are kept across theories, only each notation's declaration as
    written, on disk, for the copies interpretations make of it. *)

type site
(** What every theory's cards share: the index, the theory checking began
    from, the tags, and the declarations pages cite that no theory owns.
    Safe to use from several domains at once. *)

val site : Entity_index.t -> base:Graded.Theory.t -> tags:Tag_index.t -> store:Documentation_snapshot.Bodies.writer ->
  scopes:Entity_scope.t -> site
(** [base] is the theory {!Graded.Foundation.create} made, over which the
    theories were checked. Each notation declaration as its cards wrote it
    is kept in [store], for {!cited}, rather than in memory. [scopes] holds
    the theories a card may be displayed in. *)

val cite : site -> fallback:Graded.Theory.Presentation.t -> Graded.Documentation.entity -> unit
(** Note that a page links the declaration, if no theory owns it
    ({!Entity_index.owner}), so that {!cited} writes its card. [fallback] is
    the scope of a theory of the citing page, in which a declaration that can
    be displayed in no other is displayed; of several, the first by name is
    kept. *)

val cited : site -> (string * string) list * Graded.Documentation.entity list
(** The card assets of the cited declarations no theory owns, by site path,
    and those of them, other than theories, whose cards could name no origin:
    neither an indexed theory's command nor the logic nor the bootstrap. Each
    of the latter is a fault of the site; they are in entity order.

    A declaration is displayed in its home ({!Entity_scope.home}); one the
    logic or the bootstrap supplies in [base], or, where the prelude theory
    that names a bootstrap declaration is a page, in that theory; any other
    in the theory it was cited with. A notation an interpretation copied
    shows the declaration it copies as that theory's cards wrote it. What an interpretation transported is in
    [assets/cards/through/PAGE.js] for the page holding the interpretation;
    everything else in [assets/cards.js]. A link names such a declaration
    in its [data-e], unlike a declaration its target names. *)

type t
(** One theory's cards, for its job alone: each signature printed in it is
    kept until the value is dropped. *)

val parsed : t -> Graded.Documentation.t -> Cmarkit.Doc.t
(** A documentation as {!Graded.Documentation.parse} reads it, parsed once in
    a theory's job however many of its page, cards and search rows show it. *)

val create : site -> Graded.Theory_name.t -> Graded.Theory_document.Presentation.t ->
  source:(Graded.Source.range -> Html.t option) -> t
(** The cards of a theory's own declarations, written in its scope. [source]
    renders a range of the theory's own source as highlighted HTML, and is
    [None] for any other: a notation's card shows its declaration, a fact's
    its statement as written, and a locale's its header, with the variables
    it fixes and what it assumes. *)

val index : t -> Entity_index.t

val tags : t -> Tag_index.t

val cites : t -> Graded.Documentation.entity -> unit
(** {!cite} from one of the theory's own pages. *)

type contribution = {
  cited : Graded.Documentation.entity list;
  (** What the theory's pages noted for {!cited}, in entity order. *)
  notations : ((string * int * int) * Html.t) list;
  (** Each notation declaration the theory's cards wrote, by its source's
      URI and range, as highlighted HTML, for the copies interpretations
      make of it. *)
}
(** What one theory's cards add to their site: what its pages leave for
    the cards written once every page is. *)

val contribution : t -> contribution
(** What these cards have added to their site so far. *)

val contribute : site -> Graded.Theory.Presentation.t -> contribution -> unit
(** Add to the site what the theory's cards added to another site of the
    same theory and imports, as though they had been written here: a
    theory whose pages an earlier run wrote ({!Fragment_cache}) leaves the
    same cards to write. *)

val describe : t -> Graded.Documentation.entity -> Graded_editor.Entity_signature.part list option
(** The declaration's signature, printed at most once in this value. Displays
    that exceed the site's work allowance give the name and point to the source. *)

val authored_statement : t -> Graded.Documentation.entity -> string option
(** The statement text of a fact declared by a source statement in this theory. *)

val keyword : t -> Graded.Documentation.entity -> string option
(** The keyword that declared it, as {!Graded.Theory.keyword} gives it. *)

val fact_grades : Graded.Theory.t -> Graded.Documentation.entity -> Graded.World.t list
(** The grades of a fact's statements in a theory holding it, each once in
    statement order; none for any other declaration. *)

val grades : t -> Graded.Documentation.entity -> Graded.World.t list
(** {!fact_grades} in the theory of the cards. *)

val statement : t -> Graded.Documentation.entity -> Html.t option
(** What the declaration states, as HTML with its types and constants linked,
    for a page that already shows its keyword, name and grade: a fact's
    statements, or a constant's type, without the signature's leading keyword
    and name or the grade after each statement. [None] for one with nothing
    to state beyond its name, such as a type. *)

val written_statement : t -> Graded.Documentation.entity -> Html.t option
(** A fact's statement as written in the theory's source,
    syntax-highlighted and linked; [None] for anything but a fact the
    theory's own command states. Unlike {!statement}, this preserves class
    constraints and notation rather than displaying the elaborated
    dictionary-passing term. *)

val asset : t -> (string * string) list
(** The asset of the cards of the theory and of every declaration it owns,
    which its page holds, as its files ({!Site_content.script_asset}), each
    with its site path: the first at [assets/cards/Data.List.Basic.js] for
    [Data.List.Basic.html]. A page
    loads the asset of a popup it opens, found from the link's own target,
    which keeps repeated cards out of every HTML document. *)
