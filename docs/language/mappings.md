# Native mappings

A `native_mapping` states, in checked source, that a library type may be
presented as a target's own type when [code is generated](../export.md): the
library's `bool` as the target's Boolean, `ℕ` as its arbitrary-precision
naturals, `array α` as its vector. The declaration does not change what a
theory proves. It records the constructors, operations and laws the
presentation relies on, and the kernel checks each of them against the
declarations they name. Declaring a mapping grants no authority by itself:
an export uses it only where a target's `mappings` list selects it, and the
target library's precision, speed and failure behaviour remain separate
obligations. The [mapping reference](../../src/codegen/README.md#implementations-and-mappings)
describes how the generators use a selected mapping.

## The form

```text
native_mapping name : source_type where
  presentation clauses
  target backend keyword
```

`name` is qualified by the current namespace, and `source_type` is the type
being presented. The first clause chooses the kind of mapping, and the clauses
that follow bind the operations the target implements natively, each to a
checked fact. Every `target` clause restates the mapping for one backend,
naming it as `rust` or `ocaml` and repeating the kind's keyword. A
`///` comment before the command documents it, as for any declaration.

## Datatypes as the target's own types

A mapping whose first clause is `boolean`, `option`, `list` or `tuple` presents
a datatype. The clause names the datatype's constructors, which must be exactly
the ones the declaration has, in its order: false then true, absent then
present, nil then cons, or the one constructor of a tuple.

```text
/// Booleans are each target's own Boolean.
native_mapping boolean : bool where
  boolean False True
  reflection lift
  conjunction boolean_conjunction
  disjunction boolean_disjunction
  target rust boolean
  target ocaml boolean

/// Finite lists use native ordered collections.
native_mapping list : list α where
  list Nil Cons
  exists list_exists
  for_all list_for_all
  target ocaml list
  target rust list
```

A Boolean also names its `reflection` into propositions. Its optional
`conjunction` and `disjunction` clauses bind each connective to the law that
defines it by short-circuit evaluation, so the target may run it as its own
`&&` or `||`. A list may bind `exists` and `for_all` scans in the same way,
and an option an `or_else` alternative.
These examples are `Language.Extraction.Mappings.Boolean` and
`Language.Extraction.Mappings.List`; `Maybe` and `Product` give `option` and
`tuple`.

## Naturals

`arbitrary_precision` presents `ℕ` as the target's arbitrary-precision
naturals. Each optional clause, in this order, binds an operation to a checked
law whose definition is built from the constructors `Zero` and `Suc`, which
the checker compares with the operation's own definition:

```text
native_mapping natural : ℕ where
  arbitrary_precision
  addition natural_addition
  subtraction natural_subtraction
  multiplication natural_multiplication
  equality natural_equality
  comparison natural_comparison
  division natural_division
  numeral natural_numeral
  target rust arbitrary_precision
  target ocaml arbitrary_precision
```

This is `Language.Extraction.Mappings.Natural`. The equality answers in the
presented Boolean and the division in the presented pair, so those mappings
are imported there.

## Arrays and bit-vectors

An `array` mapping names the constructor that wraps a native vector and binds
its operations, each optional: `index`, `length`, `update`, `push`, `make` and
`fold`:

```text
native_mapping array : array α where
  array Array
  index array_index
  length array_length
  update array_update
  push array_push
  make array_make
  fold array_fold
  target rust array
  target ocaml array
```

An `unsigned_bitvector` mapping presents a type as an unsigned machine
integer of a given logical width, as a decimal literal or a parenthesised
term over the class dictionaries of its context. It supplies `encode` and
`decode` maps to and from `ℕ`, a `model` of the arithmetic and a
`certificate` that the maps represent it, and may name the finite
`evaluation` of the model's addition. Each `target` clause lists the
containers, in ascending width, from which the logical width chooses:

```text
/// The words of every finite dimension, each width in the smallest listed
/// container that holds it.
native_mapping word_view : dimension α ⇒ word α where
  unsigned_bitvector (dimension_of (univ : set α))
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
  evaluation add_evaluates_model
  certificate word_natural_representation
  target rust unsigned 8 16 32 64
  target ocaml unsigned 63 64
```

A class context before the source type, as `dimension α ⇒` here, is allowed
only for this kind of mapping, and its dictionaries are the free variables of
the maps. The widths are between 1 and 4096. This is
`Language.Extraction.Mappings.UnsignedWord`.

## Recursion models

A `recursion` mapping has no targets. It declares the finite evaluation model
that runs selected recursive definitions, over a computation datatype with
the relation that evaluates it and one law for each role:

```text
native_mapping model : computation α β where
  recursion evaluates
  return evaluates_return_iff
  recur evaluates_recur_iff
  calls evaluates_calls_iff
  results call_results_nil_iff call_results_cons_iff
  bind evaluates_bind_iff
```

The `bind` clause is optional. A model for recursion through a function-space
field has `settle` and `branch` clauses in place of the four. Both are in
`Language.Extraction.Recursion`, which says what each law must prove.
