"""Write weighted MaxSAT instances in the WCNF format as Graded definitions.

Usage: python3 -I bench/wcnf.py FILE NAME

FILE is a WCNF file in the format of the MaxSAT Evaluations since 2022, as
fetched by bench/fetch.py from bench/corpora/optimisation-maxsat.json: a
line `h l_1 ... l_k 0` is a hard clause and a line `w l_1 ... l_k 0` a soft
clause of positive integer weight w, each literal a nonzero integer whose
sign is its polarity; lines beginning with `c` are comments. It is untrusted
data and is only parsed. The instance is printed as a definition
`NAME : wcnf ℕ` of Optimisation.MaxSAT.Basic, the variable $x_v$ of the file
becoming the natural number v - 1, with the clause counts and the SHA-256 of
FILE in its documentation. The clauses keep the order of the file.
"""

import hashlib
import sys
import textwrap


def clauses(text):
    """The hard clauses and the weighted soft clauses of a WCNF text."""
    hard, soft = [], []
    for number, line in enumerate(text.splitlines(), 1):
        fields = line.split()
        if not fields or line.startswith("c"):
            continue
        if fields[0] == "p":
            raise ValueError(f"line {number}: the pre-2022 format with a `p` line is not read")
        if fields[-1] != "0":
            raise ValueError(f"line {number}: a clause must end with 0")
        literals = [int(field) for field in fields[1:-1]]
        if not literals or 0 in literals:
            raise ValueError(f"line {number}: a clause needs nonzero literals")
        if fields[0] == "h":
            hard.append(literals)
        else:
            weight = int(fields[0])
            if weight <= 0:
                raise ValueError(f"line {number}: a soft clause needs a positive weight")
            soft.append((weight, literals))
    return hard, soft


def literal(value):
    return f"Positive {value - 1}" if value > 0 else f"Negative {-value - 1}"


def clause(literals):
    return "[" + "; ".join(literal(value) for value in literals) + "]"


def wrap(items, indent, width=118):
    """Lay out list items separated by `; ` in lines of at most width characters."""
    lines, line = [], indent
    for k, item in enumerate(items):
        piece = item + (";" if k + 1 < len(items) else "")
        if line.strip() and len(line) + 1 + len(piece) > width:
            lines.append(line)
            line = indent
        line += ("" if not line.strip() else " ") + piece
    lines.append(line)
    return "\n".join(lines)


def main():
    path, name = sys.argv[1], sys.argv[2]
    data = open(path, "rb").read()
    hard, soft = clauses(data.decode("ascii"))
    variables = max(abs(value) for literals in hard + [c for _, c in soft] for value in literals)
    digest = hashlib.sha256(data).hexdigest()
    summary = (f"The weighted MaxSAT instance `{name}`: {variables} variables, {len(hard)} hard "
               f"clauses and {len(soft)} soft clauses of total weight {sum(w for w, _ in soft)}. "
               f"Written by `bench/wcnf.py` from the file of SHA-256")
    for line in textwrap.wrap(summary, 76):
        print(f"/// {line}")
    print(f"/// `{digest}`.")
    print(f"def {name} : wcnf ℕ where")
    print(f"  {name} =")
    print("    let hard =")
    print("      [" + wrap([clause(c) for c in hard], "       ").lstrip() + "] in")
    print("    let soft =")
    print("      [" + wrap([f"({w}, {clause(c)})" for w, c in soft], "       ").lstrip() + "] in")
    print("    WCNF hard soft")


if __name__ == "__main__":
    main()
