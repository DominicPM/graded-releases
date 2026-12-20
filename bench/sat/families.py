"""Write combinatorial SAT families in DIMACS CNF, as stretch targets for the native search.

Usage: python3 -I bench/sat/families.py FAMILY N [K] > FILE.cnf

  langford N       a Langford pairing of order N: two copies of each of
                   1, ..., N in 2N places, the copies of k with k places
                   between them; satisfiable exactly when N is 0 or 3 mod 4
                   (Davies, 1959)
  queens N K       a colouring of the queens graph of order N with K colours,
                   squares adjacent when they share a row, a column or a
                   diagonal; with K = N, satisfiable exactly when N is coprime
                   to 6 (Pólya, 1918)
  pigeonhole N     N + 1 pigeons in N holes, no two sharing one; unsatisfiable,
                   with refutations exponential in N for resolution (Haken,
                   1985)

The encodings are the usual direct ones: one variable for each placement or
each colour of each square, at least one of each, at most one where two
would clash. They are written to measure the `sat` tactic's native search
and kernel replay through `bench/sat/sat_bench.exe --files FILE.cnf
[--replay]`, outside the library.

The theories Logic.Propositional.SAT.Examples.Langford, .Queens and
.Pigeonhole prove the instances that check in about a minute or less, by
`sat` on statements about functions. The instances below are recorded as
stretch targets. For each, the direct encoding's native search and kernel
replay through `sat_bench.exe --replay`, in processor time on the
development machine, against the library statement's whole proof where it
was measured:

  queens 6 6       27112 clauses added; 16 s of search and 27 s of
                   replay. The library statement takes 86 s.
  langford 10      41219 clauses added; 52 s of search and 42 s of replay.
  pigeonhole 8     26635 clauses added; 16 s of search and 18 s of replay.
"""

import sys


class Formula:
    def __init__(self):
        self.count = 0
        self.clauses = []

    def variable(self):
        self.count += 1
        return self.count

    def at_least_one(self, literals):
        self.clauses.append(list(literals))

    def at_most_one(self, literals):
        literals = list(literals)
        for i, x in enumerate(literals):
            for y in literals[i + 1:]:
                self.clauses.append([-x, -y])

    def write(self, comment):
        print(f"c {comment}")
        print(f"p cnf {self.count} {len(self.clauses)}")
        for clause in self.clauses:
            print(" ".join(map(str, clause)) + " 0")


def langford(n):
    formula = Formula()
    placements = {}
    covering = {place: [] for place in range(2 * n)}
    for k in range(1, n + 1):
        for first in range(2 * n - k - 1):
            x = formula.variable()
            placements.setdefault(k, []).append(x)
            covering[first].append(x)
            covering[first + k + 1].append(x)
    for k in range(1, n + 1):
        formula.at_least_one(placements[k])
        formula.at_most_one(placements[k])
    for place in range(2 * n):
        formula.at_least_one(covering[place])
        formula.at_most_one(covering[place])
    formula.write(f"Langford pairings of order {n}")


def queens(n, colours):
    formula = Formula()
    square = {(row, column): [formula.variable() for _ in range(colours)]
              for row in range(n) for column in range(n)}
    for literals in square.values():
        formula.at_least_one(literals)
    for (row, column), literals in square.items():
        for (other_row, other_column), others in square.items():
            if (other_row, other_column) <= (row, column):
                continue
            if (row == other_row or column == other_column or
                    row + column == other_row + other_column or
                    row - column == other_row - other_column):
                for x, y in zip(literals, others):
                    formula.clauses.append([-x, -y])
    formula.write(f"colourings of the queens graph of order {n} with {colours} colours")


def pigeonhole(n):
    formula = Formula()
    pigeon = [[formula.variable() for _ in range(n)] for _ in range(n + 1)]
    for holes in pigeon:
        formula.at_least_one(holes)
    for hole in range(n):
        formula.at_most_one(pigeon[p][hole] for p in range(n + 1))
    formula.write(f"{n + 1} pigeons in {n} holes")


def main():
    family, arguments = sys.argv[1], [int(a) for a in sys.argv[2:]]
    if family == "langford" and len(arguments) == 1:
        langford(*arguments)
    elif family == "queens" and len(arguments) == 2:
        queens(*arguments)
    elif family == "pigeonhole" and len(arguments) == 1:
        pigeonhole(*arguments)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
