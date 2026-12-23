# Notation

Graded expands notation when reading a term and tries to recover the notation
when printing it. Choose a spelling that makes the mathematics easier to
recognise and preserves the meaning and scope of every variable.

This chapter assumes [definitions](definitions.md) and
[theory scope](theories.md). Reuse the notation of the declaration's actual
owner before introducing another spelling. Put optional or conflicting
interfaces in a [bundle](theories.md#namespaces-headings-and-bundles).

## Give an existing operation a readable spelling

The prelude's [order interface](../../src/mathematics/Prelude/Order.grd) declares:

```text
notation less_eq : infix "≤" | "<=" at 6 = le
```

Both spellings denote `le`. The printer normally uses the first spelling.
Using either spelling still requires a preorder dictionary.

A notation names its input pattern, precedence and expansion. Common parts are:

| Form | Meaning |
| --- | --- |
| `"literal"` | A token in the surface spelling; `\|` offers alternative spellings. |
| `x:7` | A term slot parsed at precedence 7 and used as x in the expansion. |
| `infix`, `infixl`, `infixr` | A binary operator with nonassociative, left-associative or right-associative parsing. An operator may be several literals, as `infixl "UNION" "ALL"`; its section is written with all of them, `(UNION ALL)`. |
| `prefix`, `postfix` | A unary operator written before or after its operand, as `Re z` or `n!`. For a prefix section write `(Re) ∘ g` for `real_part ∘ g`. Without parentheses `Re` needs an operand. Types distinguish an overloaded section such as `(-)` for subtraction or negation. Postfix operators have no sections, so `(!)` denotes the universal quantifier even when `!` also denotes factorial. |
| `(· ⊕ b)`, `(a ⊕ ·)` | Not a declaration form: any infix operator, however declared, also reads with one operand a placeholder `·`, as a [section](#operator-sections). |
| `binder x` | A variable or supported binder pattern, bound only where the expansion abstracts over it. |
| `binders x` | One or more binders. A pattern ending with an argument slot nests the whole notation once for each, as `∀x y. P` is `∀x. ∀y. P`; otherwise the expansion applies a closed quantifier to the slot's one abstraction, and the binders nest that quantifier within one instance. |
| `elements:0 separated by ";"` | A repeated sequence of term slots, available to a `fold` expansion, which may stand anywhere in the expansion. |
| `at 6` | The precedence of the complete notation. |
| `notation type …` | A type notation rather than a term notation. |
| `notation (input) …` / `notation (output) …` | Restrict a spelling to reading or printing. |

Higher precedence binds more tightly. Operand precedences and associativity
must agree with the intended surrounding arithmetic, application and logical
connectives. Parentheses are preferable to an unexpectedly greedy public
operator. Parsing associativity does not assert an algebraic associativity law.

## Name an operator in backticks

A binary function or predicate with no symbol of its own can be written
between its operands by enclosing its name in backticks: ``a `coprime` b`` is
`coprime a b`. Ordinary name resolution applies. Use a qualified name such as
``a `Divisibility.coprime` b``, an open or alias, or a bound variable as in
``∀R. x `R` y``. Write the name alone between the backticks, without spaces. The operator has the precedence of a relation, 6, like `≤` and `=`,
and does not associate: ``a + 1 `coprime` b ∧ P`` is
`coprime (a + 1) b ∧ P`, and a chain such as ``a `f` b `g` c`` needs
parentheses. Write the name alone, `coprime`, to use it as a function of two arguments.
To leave one argument open, use a [placeholder section](#operator-sections)
such as ``(· `coprime` b)``.

Use backticks when an operation or relation has no established symbol and
reads more clearly between its operands. Keep the library's established
notation, such as `a ∣ b`.

The printer writes an application by its name unless a notation declares the
backticked spelling, which also gives the operator its own precedence and
associativity:

```text
notation coprime_operator : infix "`coprime`" at 6 = coprime
```

Such a declaration must be an `infix`, `infixl` or `infixr` shorthand whose
expansion is the name in backticks, so the backticks never mean anything but
that name's application. Where it is in scope, ``a `coprime` b`` is read at the
declared precedence and printed in that form; a qualified spelling such as
``a `Divisibility.coprime` b`` is still the plain operator at precedence 6.

## Operator sections

Enclose an infix operator in parentheses to use it as a function of two
arguments. For example, `(≤)` denotes `le`. Include every word of a multiword
operator, as in `(UNION ALL)`. A prefix operator such as `(¬)` gives a function
of one argument.

To supply one operand of an infix operator, mark the missing operand with
`·` (U+00B7, middle dot).

| Written | Means |
| --- | --- |
| `(· ⊕ b)` | `λx. x ⊕ b`, the operator with its left operand open |
| `(a ⊕ ·)` | `λy. a ⊕ y`, the operator with its right operand open |

```text
filter (· ≤ n) xs        // λx. x ≤ n
map (1 - ·) xs           // λy. 1 - y
map (· - 1) xs           // subtraction; (- 1) is still the negation of 1
(· ∘ g)   (f ∘ ·)        // composition after, or before, a fixed function
(i ▷ ·)                  // evaluation at i, as (i ▷ ·) f is f i
(· mod 7)   (· ∈ A)   (x ∪ ·)
```

The first two examples need `filter`, `map` and the order and arithmetic
operators. Sections work with built-in and declared infix operators,
including words such as `mod` and symbols such as `▷`.

The usual precedence rules apply. In `(· ⊓ a ⊔ b)` the right operand is
`a ⊔ b` if `⊔` binds more tightly than `⊓`. In a chain the placeholder can
occupy the first or last position when the operators associate towards it.

```text
(· + a + b)     // λx. x + a + b
(a + b + ·)     // λz. a + b + z
(a ^ b ^ ·)     // λz. a ^ b ^ z, for a right-associative ^
```

Write an explicit lambda to stand for an operand in the middle of a chain
such as `(a + · + b)`, or under a more tightly bound operator such as `*`
in `(· * a + b)`. To leave both operands open, write `(⊕)`. Graded rejects
`(· ⊕ ·)` and suggests that spelling.

Graded initially gives the binder a name that cannot occur in source text.
This avoids capturing free variables. For example, `(· + x)` becomes
`λy. y + x`. Nested sections bind their own placeholders, so
`(· ≤ (1 - ·) 2)` becomes `λy. y ≤ (λx. 1 - x) 2`.

After building the term, Graded chooses the first unused name among `x`,
`y` and `z`, or `f`, `g` and `h` for a function. It adds primes if necessary.
The same rule applies to variables bound by notation templates, using the
slot names. Type inference works as for any other abstraction.

A placeholder is a syntax error outside a section, in an application, in
a binder or as a second placeholder in the same section. In expressions
such as `f(a, ·)`, the dot is a literal in a separate
[product notation](../../src/mathematics/Data/Product/Basic.grd).

The printer writes a lambda as a section when its body is an operator's
expression with the bound variable as exactly one operand in the positions
above, and nowhere else. A lambda that uses its variable twice, deeper inside
an operand, under a binder pattern, or whose binder is displayed with its type
keeps its lambda form. The operator is written with its preferred spelling.

## Scope and round-trip printing

Notation follows namespaces and `open`, imports and active bundles. A consumer
must import the owner directly; sharing nominal ancestry does not expose its
notation. A conflicting optional notation belongs in a scoped bundle rather
than a permanent reservation of an ordinary mathematical variable name.

Bundles that share a spelling are separated only by the types of their
operands, so they can still compete when an operand is itself overloaded. The
count `|s|` of `CardNotation` in `Sets.Finite.Card` and the relation
`|A| = n` of `CardinalityNotation` in `Sets.Finite.Cardinality` never meet on
a typed operand, since one takes a finite-set value and the other a set. With
both active, however, `|∅| = 0` and `|{x}| = 1` are ambiguous, because `∅`
and `{x}` denote both a set and a finite set. Annotate the literal, as in
`|(∅ : finite_set α)| = 0`, or include only the bundle the statement needs.

The printer inverts available expansions and reparses a candidate spelling.
It uses a notation only when that spelling recovers the intended term in the
current context. Otherwise it falls back to explicit readable syntax. Opening
a scope can therefore change the displayed form while leaving the term and
its proof unchanged.

An ambiguous input is an error unless its readings agree, or a single
`preferred` meaning can safely settle the ambiguity. Put `preferred` after the
precedence. Every reading must give the preferred notation's operands the same
types: preference cannot choose the type of an otherwise ambiguous operand.
Two preferred meanings remain ambiguous. The
[notation tests](../../tests/mathematics/test_notation.ml) exercise this for set
and relation images, where superficially similar expressions have different
mathematical interfaces.

Graded resolves each overloaded operator using the types of its operands
and the surrounding term. It rejects a reading as soon as the head has the
wrong type or a required class instance is missing. For a query such as
`$1 = 3 AND $2 = 4 AND …`, this lets it consider the meanings of each
operator separately without trying every combination.

In the `BinaryNumerals` bundle a numeral can also represent binary digits
of type `num`. The annotation in `(13 : num)` selects that reading. In
`(Cons 2 (Cons 3 Nil) : list num)`, the type propagates through `Cons` to
both entries. A definition’s declared type likewise constrains each entry
in a table on its right-hand side. If the input still admits many different
groupings, expansion may exceed its limit. Add parentheses or a type
annotation to narrow the search.

A literal spelled as a name is reserved while its notation is in scope, with
one exception. A word that opens a term notation directly before another of
its literals and appears nowhere else in notation is still a name. The
[finite maximum](../../src/mathematics/Algebra/BigOperators/Maximum.grd)
`max(a; i ∈ S. f i)` is an example. The word is read as the notation only
where the notation's whole shape follows it. Beside the finite maximum,
`max a b`, `max (a) b` and `pointwise max f g` therefore all use the binary
maximum. If input parses both ways, the notation is used. For example, with a
notation `box(a)` and a constant `box`, `box (a)` means the notation. Write
`(box) (a)` or the qualified name to apply the constant. The printer keeps a
constant with such a name qualified, so its output reads back whatever
argument follows. A word that opens a notation before an operand, such as the
prefix `Re z`, stays reserved. So does a word that comes later in a notation,
such as `then`.

A `glued` literal must touch the preceding operand, name or closing construct.
The [set image interface](../../src/mathematics/Sets/Set/Basic.grd) uses this to
distinguish `f[A]` from applying `f` to a list in `f [x]`.
The printer preserves the adjacency. An opening bar in `|[a, b]|` is not a
closing construct, so it does not turn the following bracket into an image.
Within a pattern, two literals joined by `glued` must touch. For example,
`e:1001 glued "." glued "hash"` accepts `p.hash`, and
`"E" glued "." glued "compare"` accepts `E.compare`. In `E. compare`, the
diagnostic identifies `compare` and reports the unwanted space.

A `/` in a pattern tells the printer where it may break a long line.
On a single line it prints a space there. For example, the printer normally
puts an opening bracket immediately after the preceding word, as in
`conv(S)`. The pattern `"EXISTS" / "(" q:0 ")"` gives `EXISTS (q)`.
A dot between two string slots has no space on either side, as in
`"d"."name"`.

Consider the expression `T^[k](x)`. Here the notation has the precedence
of an atom. The printer keeps the mark and brackets next to `T`. When
the whole expression is an argument, it prints `f (T^[k](x))`. The
parentheses make it clear that the iteration applies to `T`, even though
`f T^[k](x)` would parse the same way. A postfix mark with no further
operands needs no such parentheses, as in `f x⁻¹`.

For operands, the printer prefers notation from the same namespace over a
tuple or list literal declared elsewhere, or a spelling with several meanings.
For instance, queries store items and joins as lists of pairs but display
them as `e AS n` and `t AS x CROSS JOIN u AS y`. Outside a query a pair
still prints as a tuple. Lists retain their usual spelling alongside `#`
when both come from the same namespace.

### Limits on parsing

Parsing keeps every reading of a term until types choose among them. A term
that reads in few ways costs a bounded amount for each token, but one whose
notation is ambiguous at every operator can cost far more. An operator that
associates both ways, as `"x:50 ⊗ y:50" at 50` would, is an example. Graded
counts the items it builds while it parses. It refuses a term with
`parse.resource` when the count passes 1,100,000, or 256 for each token of a
term of more than about 4,300 tokens. The count does not depend on the time
taken or the memory available, so a term is refused at the same place on
every run.

First look for the ambiguity. Give the operator an associativity, or put
parentheses around the operands that read in several ways. A long term can
also be divided with local definitions. If the term needs the work, set
`GRADED_PARSE_ITEMS` to a larger number of items before starting Graded:

```sh
GRADED_PARSE_ITEMS=5000000 graded_cli check --root my-theories Example
```

A larger setting never changes how a term reads, only whether Graded finishes
reading it.

### Unused notation and suggested spellings

Whole-library validation reports `notation.unused` for each input notation
that no theory uses. A use in a statement, definition, proof or another
notation counts, in any active scope and with any accepted spelling. Each
overload needs a use of its own. Documentation does not count.

The `notation.available` hint suggests the printer’s preferred spelling
when it can replace the source expression without changing the term. Graded
reparses the whole fragment in the original scope, adding parentheses where
needed. The hint covers three cases.

- **Named constants.** Graded can suggest an active notation for an applied
  operation. It skips the constant’s defining equations and applications
  with too few arguments. It also skips a replacement such as `P(x) = y`
  if removing the constant’s name loses information needed to infer a
  binder’s type.
- **More specific notation.** The printer can replace `¬(a = b)` with
  `a ≠ b`, or `¬(x ∈ s)` with `x ∉ s` where available. Both alternatives
  express more of the term in one notation. There is no such replacement
  for `¬(p ∧ q)`.
- **Operator sections.** The hint for `λx. x ≤ n` suggests `(· ≤ n)` and
  covers the lambda and any enclosing parentheses. Graded skips typed or
  pattern binders, multiple binders, repeated uses of the variable and
  bodies such as `λf. f i` that lack an operator. It also skips a section
  if the notation is hidden, if printing would expand an abbreviation such
  as `?c`, or if the section would leave a type undetermined when displayed
  on its own, as in `λx. x ≤ (0 : ℕ)`. A suggested section suppresses
  further hints on applications inside the lambda.

### Redundant parentheses

The `syntax.redundant_parentheses` hint covers a pair of grouping parentheses
and their contents. Its suggested edit removes just the parentheses. Graded
reparses the whole fragment in the same scope. The syntax and command boundary
must stay the same, as must the steps of a structured proof. You can remove
each suggested pair separately or all the suggested pairs in a fragment
together, including both pairs in `((a))`.

For example, the hint applies to `(f x) + y`, `(a + b) + c` for left-associative
`+`, `(α × β) → γ` when `×` binds more tightly than `→`, and `α → (β → γ)`.
It also applies inside `∀x. (x ∧ p) ⇒ x`. Removing parentheses would change
the reading of `p + (q + r)`, `(α → β) → γ`, `(λx. t) y` and `(∀x. P x) ∧ Q`.

Command boundaries matter. In `assume h: p ∧ (∀next. Q next)` followed
by another step on the next line, the parentheses stop the bound name
`next` from starting a proof step. Graded also preserves brackets around
a bar that might otherwise separate alternatives. Tuples `(a, b)`, unit
`()`, type annotations `(x : T)`, typed binders `∀(x : T).`, sections
`(· ⊕ b)` and `(⊕)`, and arguments such as `[of (f x)]` require their
own parentheses.

For types, reparsing suffices. For terms, the hint also takes readability
into account. It assumes familiar conventions within a theory or bundle,
such as the precedence of `a + b ⋅ c` and `n mod b ^ k`, the grouping of a
repeated operator in `a + b + c`, application binding more tightly than any
infix operator, and the usual scope of relations and binders in
`x ∈ A ∧ y ∈ B` and `p ∧ ∀x. P x`. It keeps parentheses in
the following cases even when the parser could do without them.

- A relation inside another relation or on the right of a definition,
  as in `x = (y = z)`, `(a == b) = (c == d)` and `f x = (y = z)`.
- An infix expression or an application after a prefix operator, as in
  `¬(p - 1 ∣ k)`, `-(a ^ b)`, `↑(Suc n)` and `notb (f x)`. Without them,
  `↑Suc n` reads as the operator applied to `Suc` alone.
- A binder followed by more text, as in `(↑(Σa < p. f a) : ℚ)` and
  `[m ..< m + (Σn ← ns. n)]`, unless only the surrounding group or notation
  closes there, as in `{x | (∀y. P y)}`.
- A binder with an infix body as the right operand of a relation or
  operation, as in `d ∣ (Σa < p. f a - g a)`.
- Different operators of equal precedence, as in `(x mod p) ⋅ y`,
  `(a ⋅ b) mod p`, `(a - b) + c`, `(m + k) # xs` and `x # (ys ++ zs)`, and
  operators of one rank from different families. Only the precedence table
  says how such operators group. Repeating the same operator, as in
  `(a + b) + c` and `xs ++ (ys ++ zs)`, allows removal, as do operators of
  one family at different precedences, as in `(a ⋅ b) + c`.

When reviewing notation, check the expansion and inferred types alongside
the printed form. Print an abstract and a concrete instance, reparse the exact
printed statement in its intended scope, and check ordinary surrounding
notation. Successful parsing alone does not establish that a spelling denotes
the intended operation.

## Binding is determined by the expansion

A binder slot binds occurrences only inside the corresponding abstractions in
the expansion. An `over` list makes the scoped argument slots explicit. The
[asymptotics interface](../../src/mathematics/Analysis/Asymptotics/Basic.grd)
contains:

```text
notation big_o_at_top : f:7 "=O[" binder n over f g "→" "∞" "]" g:7 at 6 =
  big_o at_top (λn. f) (λn. g)
```

The example needs the operations, filter and class context from that theory.
In `A n =O[n → ∞] B n`, the binder scopes over both sides. The expansion
abstracts over the same slot twice, at one type, in separate branches; one
abstraction cannot be nested inside the other.

An argument outside those abstractions is outside the binder's scope. The
[shared binder tests](../../tests/language/test_mixfix.ml) also use a variable
filter slot: it must not accidentally capture the displayed variable. Every
slot named by `over` must appear under the declared abstraction; other slots
placed there must not mention its bound variable.

To print this notation, both function positions must really be abstractions.
The printer chooses one fresh name that captures nothing in either body. An
application such as `big_o at_top A B` remains an application when the required
abstractions are absent. The notation does not silently eta-expand functions.

A `binders` slot followed by more of the pattern, as in the set of values
`{(x, y) | x y. P x y}` of [`Sets.Set.Basic`](../../src/mathematics/Sets/Set/Basic.grd),
binds its variables by the quantifier its expansion applies to the slot's
abstraction: the set is `{z | ∃x. ∃y. P x y ∧ z = (x, y)}`, not a set of sets.
The quantifier must be closed, and the slot must label one abstraction. The
printer writes the longest run of that quantifier whose innermost body matches
the rest of the expansion as one instance.

Pattern binders, such as a pair pattern in `λ(a, b). t`, use registered binder
syntax. Their templates abstract over each bound slot once. This allows useful
patterns while retaining a checkable account of variable scope.

## Delimiters and recursive syntax

Parentheses and braces delimit terms for the surrounding command syntax, so a
notation pairs them, with each delimiter spelt one way. Square brackets need
not be paired: an interval can spell `]a, b[` while lists spell `[a; b]`.
When a surrounding command itself uses brackets, parenthesise the term, as in
a fact transformation `f[where s = (]a, b[)]`.

Use a syntax category when one repeated grammatical structure deserves its own
interface. The [mixfix tests](../../tests/language/test_mixfix.ml) define
right-nested tuples this way:

```text
syntax last_component : tuple_rest ::= x:0
syntax more_components : tuple_rest ::= x:0 "," rest:tuple_rest
notation tuple : "⟨" x:0 "," rest:tuple_rest "⟩" at 1001
  where tuple x (last_component y) = Duo x y
      | tuple x (more_components y rest) = Duo x (tuple y rest)
```

This excerpt assumes the fixture's `data duo α β = Duo α β`. The recursive
category collects components, and the translation equations give each form a
meaning. For example, `⟨a, b, c⟩` expands to `Duo a (Duo b c)`. The syntax
category defines a grammar. The printer inverts the same translation. Binder categories additionally declare their binding templates.

If several equations can print a term, Graded prefers the most specific
one. It counts the structure matched by each equation and its calls,
including repeated variables. For instance, `entry (punned l) = Duo l l`
takes priority over `entry (labelled l v) = Duo l v` when both components
are equal. Ties favour the equation that recovers more syntax, so
`Duo a (Duo b c)` prints as the triple `⟨a, b, c⟩`.

### Juxtaposition

A notation normally needs a token of its own. A translation can instead
place two or more slots side by side if at least one belongs to a syntax
category. For example, this grammar represents function calls such as
`f x y` in an embedded language.

```text
syntax only_argument : arguments ::= e:1001
syntax more_argument : arguments ::= earlier:arguments e:1001
bundle CallNotation where
  notation call : f:1001 args:arguments at 999
    where call f (only_argument e) = Call f e
        | call f (more_argument earlier e) = Call (call f earlier) e
end
```

The excerpt assumes `data expr = Leaf prop | Call expr expr`.
Juxtaposition already means application, so such a notation is declared
only in a bundle and read only where the bundle is included, and it reads
below application, at a precedence under 1000. Were it an atom, a
call could stand as an argument of an application, and `g a b` would also
read `g (a b)`; below application, an argument that is a call is
parenthesised, as `f (g x)` is in the language it writes.

Where the bundle is included, `f x y` reads both as an application and as a
call, and the types of `f` and its arguments choose: an application needs
a function and a call an expression, so `Leaf p` is an application and
`(Leaf p) (Leaf q)` a call. Juxtaposed variables of no other known type
are ambiguous, so a display that leaves their types open writes them, as
`(f:expr) (x:expr) (y:expr)`; give them types, as `fixes` does, to write
`f x y`.

A string, numeral or character slot belongs to a notation whose template
spells the literal (see [literal slots](#literal-slots)); a translation's
equations take terms and productions. An argument slot at atom precedence
reads a string literal through the string notation in scope, so a
production such as `"~" label:1001` takes `~"x"` and prints it back.

## Words of the outer syntax

Commands and proof steps are found before any notation is known, so a
literal may not be spelt with a word that divides a command or step into
its parts wherever it stands: `theory`, `where`, `by`, `at`, `grade`,
`fixes`, `assumes`, `shows`, `obtains`, `and`, `for`, `proof`, `qed`,
`using`, `via`, `satisfying`, `termination` and `productivity`. The words
`if`, `then`, `else`, `case`, `of`, `let` and `in` are term syntax of their
own and may open and continue a notation.

A word that begins a command or a proof step, such as `fun`, `with`, `from`
or `end`, may be a literal: the outer syntax takes it for one only where a
command or step may begin, and hands it to the term parser everywhere else.
A notation for a programming language may so write
`fun x -> e` and `match e with | p -> e'`:

- Inside parentheses, braces or brackets the word is always the term's.
- Outside them, a command word begins a command unless it follows `.`, `+`
  or `=`, as in `f = fun x -> e`. A `fun` begins one only in its
  declaration form, its name and any marks followed by the colon of its
  type, as in `fun f : α → β where`, or with a grade bound; elsewhere,
  as in `fun x -> fun y -> e`, it is the term's.
- A claim, `have` or `show`, runs to its proof, so a proof-step word within
  it is the term's. In a forward step, such as `assume`, `note` or
  `let ?m = …`, a proof-step word that begins a line begins a step. Later
  on its line, `from` and `with` begin one only when the step their facts
  are for follows on the same line, as in `note h with h have …`, just as
  `then` and `moreover` begin one only before a step. So
  `let ?m = match e with | p -> u` keeps its `with`, but a `with` that
  begins a line of the term ends the term there.

Parenthesise the term where the outer syntax would take the word.

## Literal slots

Literals also require a declared interpretation. A numeral-looking token does
not give an arbitrary type a natural-number structure.

| Slot / template | Interpretation |
| --- | --- |
| `n:numeral` | An arbitrary-size numeral of at least 2. |
| `binary one bit0 bit1 n` | A term built from the leading one and binary digit constructors. |
| Type `binary base double successor n` | A nullary leading base followed by unary zero/one digit constructors. |
| `c:character` | One Unicode scalar value, written as a character literal. |
| `s:string` | A sequence of character values, written as a string literal. |

The numeral slot accepts decimal, hexadecimal `0x2A`, binary `0b101010` and
octal `0o52`; these examples all denote 42 and print in decimal. The spellings
`0` and `1` are outside this slot and need their own declarations. Type numerals
use a distinct expansion from term numerals: 12 has binary digits `1100`, so
it becomes `double (double (successor base))`. A malformed constructor chain
remains in explicit syntax instead of being presented as a numeral.

Character and string literals accept literal characters and the escapes
`\\`, `\"`, `\'`, `\n`, `\t` and `\u{…}`. The last names a Unicode scalar
value in hexadecimal; it is not an arbitrary machine code unit.
`scalar zero one positive c` expands a scalar through the supplied zero, one
and positive-numeral representations. `characters cons nil element s` folds
the character template over a string, ending in nil.

The library's [character](../../src/mathematics/Data/Char/Basic.grd) and
[string](../../src/mathematics/Data/String/Basic.grd) interfaces supply these
representations. Their string notation fixes its empty list at `list char`,
so an empty list at an unrelated element type does not print as `""`.
The printer escapes nonprinting characters. An invalid scalar value or a list
that does not end in the required nil retains its ordinary term spelling.
Literal printing is a readable mathematical interface, not a serialisation
format for arbitrary terms.
