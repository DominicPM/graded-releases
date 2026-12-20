"""Write fetched linear and mixed integer programmes as Graded definitions.

Usage: python3 -I bench/optimisation_lp.py stigler PATH/stigler_diet.py NAME
       python3 -I bench/optimisation_lp.py mps PATH/INSTANCE.mps NAME
       python3 -I bench/optimisation_lp.py mip PATH/INSTANCE.mps NAME
       python3 -I bench/optimisation_lp.py text PATH/INSTANCE.mps NAME

The input files come from bench/fetch.py with the manifests
bench/corpora/optimisation-lp.json and bench/corpora/optimisation-milp.json
and are untrusted data: the Stigler
sample is parsed with the ast module, never run, and only its numeric
literals are read, from their source text, so no number passes through a
float. The definition printed is a `programme ℕ ℚ` of
Optimisation.Linear.Model whose numbers are the exact rationals of the
decimals in the file.

stigler: Stigler's diet as stated in the OR-Tools sample. Variable i is the
daily spending, in dollars, on food i in the order of the data table, and
the data give each nutrient per dollar; the cost is the total spending,
minimised, subject to each nutrient's daily minimum and to nonnegative
spending.

mps: the programme the checked reader `parse_mps` of
Optimisation.Linear.Format.MPS reads from a free MPS file, numbered as
`number (names P) P` numbers it, so that a certificate the native search
finds for the definition printed is a certificate for the programme the
library reads from the file. Each L row gives an at_most constraint, each
G row an at_least constraint and each E row both, in the order of ROWS,
each form listing its terms in the order of COLUMNS; then the constraints
of the BOUNDS records in their order; then the lower bound zero of each
variable that BOUNDS gives no lower-side bound, in the order of `names`.
`names` lists each variable at its last occurrence among the variables of
the cost and then of the constraints. Bounds of types BV, LI and UI are
read as the reader reads them. RANGES, an objective constant and integer
columns are refused; the reader's other refusals are not repeated here,
since the kernel's reading of the text is what counts.

mip: the mixed integer programme the checked reader `parse_mps` of
Optimisation.Integer.Format reads from a free MPS file, numbered as
`number (names (relaxation P)) P` numbers it: its relaxation as for mps,
named NAME_relaxation, and its integer variables, those whose COLUMNS
records lie between the markers 'INTORG' and 'INTEND' and those with a
bound of type BV, LI or UI, each at its last occurrence in that order, by
their numbers. The definitions printed use Optimisation.Integer.Model
qualified as Integer.

text: the file's text as a Graded string definition, its line ends written
as line feeds and the blanks that end its lines left out; MPS readers
treat a carriage return as a blank and ignore blanks after a record's last
token.
"""

import ast
import sys
from fractions import Fraction


def rational(text):
    """The Graded numeral of the exact rational of a decimal numeral."""
    value = Fraction(text)
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator} / {value.denominator}"


def argument(text):
    """The numeral of `rational`, parenthesised where it is a quotient or a
    negation, so that it can stand as an argument of an application."""
    numeral = rational(text)
    return f"({numeral})" if "/" in numeral or numeral.startswith("-") else numeral


WIDTH = 100


def form(terms, prefix, suffix):
    """PREFIX, the form as a list of terms and SUFFIX, wrapped after a
    term's semicolon so that no line exceeds WIDTH; continuation lines start
    under the first term."""
    items = [f"({i}, {rational(a)})" for i, a in terms]
    indent = " " * (len(prefix) + 1)
    lines, current = [], prefix + "["
    for k, item in enumerate(items):
        last = k + 1 == len(items)
        piece = item + ("" if last else ";")
        needed = len(current) + 1 + len(piece) + (1 + len(suffix) if last else 0)
        if current.strip() not in ("", prefix.strip() + "[") and needed > WIDTH:
            lines.append(current)
            current = indent + piece
        else:
            current += ("" if current.endswith("[") else " ") + piece
    current += "]" + suffix
    lines.append(current)
    return "\n".join(lines)


def programme(name, doc, constraints, cost, sense):
    lines = [f"/// {line}".rstrip() for line in doc]
    lines.append(f"def {name} : programme ℕ ℚ where")
    lines.append(f"  {name} =")
    lines.append("    Programme")
    for k, (kind, terms, bound) in enumerate(constraints):
        opener = "      [" if k == 0 else "       "
        closer = "]" if k + 1 == len(constraints) else ";"
        lines.append(form(terms, f"{opener}{kind} ", f" {argument(bound)}{closer}"))
    lines.append(form(cost, "      ", ""))
    lines.append(f"      {sense}")
    return "\n".join(lines) + "\n"


def numeric_text(source, node):
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return "-" + numeric_text(source, node.operand)
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        return ast.get_source_segment(source, node)
    raise ValueError("not a numeral: " + ast.dump(node))


def assigned_list(tree, name):
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and any(
                isinstance(target, ast.Name) and target.id == name for target in node.targets):
            if isinstance(node.value, ast.List):
                return node.value
    raise ValueError("no list assigned to " + name)


def stigler(path, name):
    with open(path, encoding="utf-8") as stream:
        source = stream.read()
    tree = ast.parse(source)
    nutrients = []
    for row in assigned_list(tree, "nutrients").elts:
        label, minimum = row.elts
        nutrients.append((label.value, numeric_text(source, minimum)))
    foods = []
    for row in assigned_list(tree, "data").elts:
        values = [numeric_text(source, cell) for cell in row.elts[3:]]
        foods.append((row.elts[0].value, values))
    if len(nutrients) != 9 or len(foods) != 77 or any(len(v) != 9 for _, v in foods):
        raise ValueError("unexpected table shape")
    constraints = []
    for j, (label, minimum) in enumerate(nutrients):
        terms = [(i, values[j]) for i, (_, values) in enumerate(foods) if Fraction(values[j]) != 0]
        constraints.append(("at_least", terms, minimum))
    for i in range(len(foods)):
        constraints.append(("at_least", [(i, "1")], "0"))
    cost = [(i, "1") for i in range(len(foods))]
    doc = ["Stigler's diet: daily dollars spent on each of 77 foods, minimised",
           "subject to nine nutrient minimums and nonnegative spending."]
    return programme(name, doc, constraints, cost, "Minimise")


def records(path):
    """The records of an MPS file as Optimisation.Linear.Format.MPS reads
    them: its lines of blank-separated tokens, leaving out empty lines and
    comments."""
    with open(path, encoding="ascii") as stream:
        lines = [line.split() for line in stream]
    return [tokens for tokens in lines if tokens and not tokens[0].startswith("*")]


def read_mps(path):
    """The direction, the number of constrained rows, the constraints and
    cost numbered by `names`, the integer variables by their numbers, and
    the names, of the programme Optimisation.Linear.Format.MPS reads from a
    free MPS file."""
    sense, objective = "Minimise", None
    rows, entries, sides, bounds, marked = [], [], {}, [], []
    section, inside = None, False
    for tokens in records(path):
        if tokens[0] == "NAME":
            continue
        if len(tokens) == 1:
            section = tokens[0]
            if section not in ("OBJSENSE", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"):
                raise ValueError("unsupported section " + section)
        elif section == "OBJSENSE":
            sense = {"MIN": "Minimise", "MAX": "Maximise"}[tokens[0]]
        elif section == "ROWS":
            kind, row = tokens
            if kind == "N":
                objective = objective or row
            elif kind in ("L", "G", "E"):
                rows.append((kind, row))
            else:
                raise ValueError("row type " + kind)
        elif section == "COLUMNS":
            if len(tokens) == 3 and tokens[1] == "'MARKER'":
                if tokens[2] == "'INTORG'" and not inside:
                    inside = True
                elif tokens[2] == "'INTEND'" and inside:
                    inside = False
                else:
                    raise ValueError("unbalanced integrality markers")
                continue
            column, pairs = tokens[0], tokens[1:]
            if inside:
                marked.append(column)
            for k in range(0, len(pairs), 2):
                entries.append((column, pairs[k], pairs[k + 1]))
        elif section == "RHS":
            pairs = tokens[1:]
            for k in range(0, len(pairs), 2):
                if pairs[k] == objective:
                    raise ValueError("objective constant")
                sides[pairs[k]] = pairs[k + 1]
        elif section == "BOUNDS":
            kind, column = tokens[0], tokens[2]
            if kind not in ("UP", "LO", "FX", "FR", "MI", "PL", "BV", "LI", "UI"):
                raise ValueError("bound type " + kind)
            bounds.append((kind, column, tokens[3] if len(tokens) > 3 else "0"))
        else:
            raise ValueError("a data record outside the data sections")
    if inside:
        raise ValueError("unbalanced integrality markers")

    def row_form(row):
        return [(column, value) for column, r, value in entries if r == row]

    constraints = []
    for kind, row in rows:
        form, bound = row_form(row), sides.get(row, "0")
        if kind in ("L", "E"):
            constraints.append(("at_most", form, bound))
        if kind in ("G", "E"):
            constraints.append(("at_least", form, bound))
    for kind, column, value in bounds:
        if kind in ("UP", "UI", "FX"):
            constraints.append(("at_most", [(column, "1")], value))
        if kind in ("LO", "LI", "FX"):
            constraints.append(("at_least", [(column, "1")], value))
        if kind == "BV":
            constraints += [("at_most", [(column, "1")], "1"), ("at_least", [(column, "1")], "0")]
    cost = row_form(objective)

    def last_occurrences(listed):
        # Each item at its last occurrence, as deduplicate keeps them.
        last = {v: k for k, v in enumerate(listed)}
        return [v for k, v in enumerate(listed) if last[v] == k]

    def names():
        return last_occurrences([v for v, _ in cost] + [v for _, form, _ in constraints for v, _ in form])

    lowered = {column for kind, column, _ in bounds if kind in ("LO", "FX", "FR", "MI", "LI", "BV")}
    raised = {column for kind, column, _ in bounds if kind in ("UP", "FX", "FR", "PL", "UI", "BV")}
    integers = last_occurrences(marked + [column for kind, column, _ in bounds if kind in ("BV", "LI", "UI")])
    if any(v not in raised for v in integers):
        raise ValueError("an integer column with no upper-side bound")
    constraints += [("at_least", [(v, "1")], "0") for v in names() if v not in lowered]
    named = names()
    position = {v: i for i, v in enumerate(named)}
    numbered = [(kind, [(position[v], a) for v, a in form], bound) for kind, form, bound in constraints]
    # An integer column missing from the names takes the position just
    # past them, as `position` gives it.
    numbered_integers = [position.get(v, len(named)) for v in integers]
    return sense, len(rows), numbered, [(position[v], a) for v, a in cost], numbered_integers, named


def mps(path, name):
    sense, row_count, numbered, cost, integers, named = read_mps(path)
    if integers:
        raise ValueError("integer columns: write the programme with mip")
    doc = [f"The Netlib programme {name} as the MPS reader reads it, {row_count} rows over",
           f"{len(named)} columns, numbered by their names."]
    return programme(name, doc, numbered, cost, sense)


def mip(path, name):
    sense, row_count, numbered, cost, integers, named = read_mps(path)
    doc = [f"The relaxation of the mixed integer programme {name} as the MPS reader",
           f"reads it, {row_count} rows over {len(named)} columns, numbered by their names."]
    relaxation = programme(name + "_relaxation", doc, numbered, cost, sense)
    listed = "; ".join(str(i) for i in integers)
    return (relaxation + "\n" + f"/// The mixed integer programme {name}: its relaxation and its\n"
            + f"/// {len(integers)} integer variables, numbered by their names.\n"
            + f"def {name} : Integer.programme ℕ ℚ where\n  {name} = Integer.Programme {name}_relaxation [{listed}]\n")


def text(path, name):
    with open(path, encoding="ascii") as stream:
        lines = stream.read().replace("\r\n", "\n").split("\n")
    content = "\n".join(line.rstrip(" ") for line in lines)
    if any(c in content for c in "\"\\\t\r"):
        raise ValueError("the text would need escapes")
    return f"def {name} : string where\n  {name} = \"{content}\"\n"


def main(arguments):
    writers = {"stigler": stigler, "mps": mps, "mip": mip, "text": text}
    if len(arguments) != 3 or arguments[0] not in writers:
        sys.exit(__doc__)
    kind, path, name = arguments
    sys.stdout.write(writers[kind](path, name))


if __name__ == "__main__":
    main(sys.argv[1:])
