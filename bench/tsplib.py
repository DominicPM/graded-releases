"""Write a TSPLIB instance's distance table as Graded definitions, or a
whole example theory proving its optimum.

Usage: python3 -I bench/tsplib.py INSTANCE NAME [--theory MODULE]
                                  [--solution SOLUTION] [--tour TOUR]
                                  [--branch]

INSTANCE is a TSPLIB 95 file (.tsp or .vrp, or .tsp.gz as in the archive
fetched by bench/fetch.py from bench/corpora/optimisation-tsplib.json; the
CVRPLIB instances of bench/corpora/optimisation-cvrplib.json use the same
format). It is untrusted data and is only parsed. The distances follow the
TSPLIB 95 definitions for the coordinate types EUC_2D, ATT and GEO, rounded
to integers exactly as the format prescribes, or are read from an explicit
matrix in the LOWER_ROW, UPPER_ROW or FULL_MATRIX format, so the table is
the instance's own integer distance function. The output is a documented
definition `NAME : list (list ℕ)`, row `i` holding the distances from city
`i`, the TSPLIB node `i + 1`, with the SHA-256 of the decompressed instance
file in its documentation. A vehicle routing instance, with a capacity and
a DEMAND_SECTION, must have its depot at node 1, which becomes city 0; its
demands are printed as a definition `NAME_demands : list ℕ`, indexed by
city, with the capacity in its documentation.

With --theory MODULE, the script prints instead the whole theory MODULE:
its documentation, imports, the table and, for a vehicle routing instance,
the demands, with their distance and demand functions, then the headline
`NAME_optimum` proved by the `vehicle_routing` or `tsp` method and a forged
certificate refused by computation. The optimum is the cost of the
instance's best known solution, given with --solution (a CVRPLIB solution
file), or of its optimal tour, given with --tour; the script checks that
the solution serves every customer once within the capacity, or that the
tour visits every city once, and computes its cost under the table, which
must agree with any cost the solution file records. Nothing else from the
solution or tour enters the theory: the method finds its own certificate.

Without --theory, --solution prints the cost of the solution's routes to
standard error, and --tour prints the cost of the tour to standard error
and the tour, rotated to start at city 0, as a definition
`NAME_tour_stops : list ℕ` of its stops after city 0.

With --branch and --tour, the script searches by branch and bound over
1-trees for a certificate that no tour is shorter than the given tour, the
`fixing_tree` checked by Optimisation.Routing.BranchBound.certifies. Each
node forces some edges into the tour and forbids others; its distances are
lengthened by a surcharge of twice the longest distance for every edge not
forced, and by an exclusion of the number of cities times the longest
distance for every forbidden edge. Subgradient optimisation, started from
the parent's multipliers, looks for a Held-Karp bound of those distances
reaching the tour's length plus the surcharge for the legs whose edges are
not forced; a node where it succeeds is a leaf. Otherwise the node
branches, first forbidding and then forcing the heaviest edge of its
lightest 1-tree that is not forced and meets a city of degree above two.
The certificate is printed as a definition `NAME_branching : fixing_tree`,
with the numbers of nodes and leaves to standard error. The search is
untrusted; the kernel evaluates the bound at each leaf.
"""

import argparse
import gzip
import hashlib
import math
import sys
import textwrap


def read(path):
    with open(path, "rb") as stream:
        data = stream.read()
    if path.endswith(".gz"):
        data = gzip.decompress(data)
    return data


SECTIONS = ("NODE_COORD_SECTION", "EDGE_WEIGHT_SECTION", "DEMAND_SECTION", "DEPOT_SECTION")


def parse(text):
    """The header fields and the numeric fields of each data section."""
    header, sections, section = {}, {}, None
    for line in text.splitlines():
        line = line.strip()
        if not line or line == "EOF":
            continue
        keyword = line.split(":")[0].strip()
        if keyword in SECTIONS:
            section = keyword
            sections[section] = []
        elif section and all(_number(field) for field in line.split()):
            sections[section].extend(line.split())
        elif ":" in line:
            section = None
            key, value = line.split(":", 1)
            header[key.strip()] = value.strip()
        else:
            raise ValueError("unexpected line: " + line)
    return header, sections


def _number(field):
    try:
        float(field)
        return True
    except ValueError:
        return False


def coordinates(header, sections):
    fields = sections["NODE_COORD_SECTION"]
    points = [(float(fields[k + 1]), float(fields[k + 2])) for k in range(0, len(fields), 3)]
    if [int(fields[k]) for k in range(0, len(fields), 3)] != list(range(1, len(points) + 1)):
        raise ValueError("nodes are not numbered 1 to DIMENSION in order")
    return points


def nint(x):
    return int(x + 0.5)


def geographic(coordinate):
    """Latitude and longitude in radians, as TSPLIB 95 defines them."""
    pi = 3.141592
    result = []
    for value in coordinate:
        degrees = int(value)
        minutes = value - degrees
        result.append(pi * (degrees + 5.0 * minutes / 3.0) / 180.0)
    return result


def distance(kind, a, b):
    dx, dy = a[0] - b[0], a[1] - b[1]
    if kind == "EUC_2D":
        return nint(math.sqrt(dx * dx + dy * dy))
    if kind == "ATT":
        r = math.sqrt((dx * dx + dy * dy) / 10.0)
        t = nint(r)
        return t + 1 if t < r else t
    if kind == "GEO":
        (lat_a, long_a), (lat_b, long_b) = geographic(a), geographic(b)
        q1 = math.cos(long_a - long_b)
        q2 = math.cos(lat_a - lat_b)
        q3 = math.cos(lat_a + lat_b)
        return int(6378.388 * math.acos(0.5 * ((1.0 + q1) * q2 - (1.0 - q1) * q3)) + 1.0)
    raise ValueError("unsupported EDGE_WEIGHT_TYPE " + kind)


def explicit(header, sections):
    """The matrix of an EXPLICIT instance, symmetric in its triangular
    formats."""
    size = int(header["DIMENSION"])
    weights = [int(field) for field in sections["EDGE_WEIGHT_SECTION"]]
    layout = header["EDGE_WEIGHT_FORMAT"]
    rows = [[0] * size for _ in range(size)]
    if layout == "FULL_MATRIX":
        cells = [(i, j) for i in range(size) for j in range(size)]
    elif layout == "LOWER_ROW":
        cells = [(i, j) for i in range(size) for j in range(i)]
    elif layout == "UPPER_ROW":
        cells = [(i, j) for i in range(size) for j in range(i + 1, size)]
    else:
        raise ValueError("unsupported EDGE_WEIGHT_FORMAT " + layout)
    if len(weights) != len(cells):
        raise ValueError("EDGE_WEIGHT_SECTION has the wrong number of entries")
    for (i, j), weight in zip(cells, weights):
        rows[i][j] = weight
        if layout != "FULL_MATRIX":
            rows[j][i] = weight
    return rows


def table(header, sections):
    kind = header["EDGE_WEIGHT_TYPE"]
    if kind == "EXPLICIT":
        rows = explicit(header, sections)
    else:
        points = coordinates(header, sections)
        rows = [[0 if i == j else distance(kind, a, b) for j, b in enumerate(points)]
                for i, a in enumerate(points)]
    if len(rows) != int(header["DIMENSION"]):
        raise ValueError("DIMENSION does not match the distances")
    return rows


def demands(header, sections):
    """The demands indexed by city, after checking that the depot is node 1."""
    fields = [int(field) for field in sections["DEMAND_SECTION"]]
    nodes, values = fields[0::2], fields[1::2]
    if nodes != list(range(1, int(header["DIMENSION"]) + 1)):
        raise ValueError("demands are not given for nodes 1 to DIMENSION in order")
    if [int(field) for field in sections.get("DEPOT_SECTION", ["1", "-1"])] != [1, -1]:
        raise ValueError("the depot is not node 1 alone")
    return values


def routes(text):
    """The routes of a CVRPLIB solution file, customers numbered by city."""
    return [[int(field) for field in line.split(":", 1)[1].split()]
            for line in text.splitlines() if line.startswith("Route")]


def tour(text):
    cities, inside = [], False
    for line in text.splitlines():
        line = line.strip()
        if line.startswith("TOUR_SECTION"):
            inside = True
        elif inside:
            for field in line.split():
                if field == "-1":
                    return cities
                cities.append(int(field) - 1)
    return cities


def cost(rows, cities):
    return sum(rows[cities[k]][cities[(k + 1) % len(cities)]] for k in range(len(cities)))


def symmetric_weights(rows, multipliers):
    size = len(rows)
    return [[min(rows[u][v], rows[v][u]) + multipliers[u] + multipliers[v]
             for v in range(size)] for u in range(size)]


def one_tree(weights):
    """The weight of a least 1-tree under `weights`, a spanning tree of the
    cities 1, ..., n - 1 by Prim's method with the two lightest legs at city
    0, the degree of each city in it, and its edges, the smaller city
    first."""
    size = len(weights)
    degrees, edges = [0] * size, []
    inside, total = {1}, 0
    best = {v: (weights[1][v], 1) for v in range(2, size)}
    while best:
        city = min(best, key=lambda v: best[v][0])
        weight, parent = best.pop(city)
        total += weight
        degrees[city] += 1
        degrees[parent] += 1
        edges.append((min(city, parent), max(city, parent)))
        inside.add(city)
        for v in best:
            if weights[city][v] < best[v][0]:
                best[v] = (weights[city][v], city)
    lightest = sorted(range(1, size), key=lambda v: weights[0][v])[:2]
    for v in lightest:
        total += weights[0][v]
        degrees[v] += 1
        edges.append((0, v))
    degrees[0] = 2
    return total, degrees, edges


def held_karp(rows, multipliers):
    """The bound of Bounds.held_karp for natural `multipliers`."""
    total, _, _ = one_tree(symmetric_weights(rows, multipliers))
    return max(0, total - 2 * sum(multipliers))


def subgradient(rows, upper, iterations=2000, start=None):
    """Natural multipliers by subgradient optimisation with the step of
    Held, Wolfe and Crowder towards the upper bound `upper`, starting from
    the multipliers `start` or from zero, and the number of iterations
    made. Each iterate is rounded and shifted to natural numbers, which
    does not change the 1-tree bound, and the best rounded iterate is
    kept."""
    size = len(rows)
    start = start or [0] * size
    real = [float(x) for x in start]
    best, best_bound = list(start), held_karp(rows, start)
    scale, stall = 2.0, 0
    for iteration in range(iterations):
        rounded = [int(round(x)) for x in real]
        lowest = min(rounded)
        natural = [x - lowest for x in rounded]
        weights = symmetric_weights(rows, natural)
        total, degrees, _ = one_tree(weights)
        value = max(0, total - 2 * sum(natural))
        if value > best_bound:
            best, best_bound, stall = natural, value, 0
        else:
            stall += 1
            if stall >= 20:
                scale, stall = scale / 2.0, 0
        gradient = [d - 2 for d in degrees]
        norm = sum(g * g for g in gradient)
        if norm == 0 or scale < 1e-4 or best_bound >= upper:
            return best, best_bound, iteration + 1
        step = scale * (upper - (total - 2 * sum(natural))) / norm
        real = [x + step * g for x, g in zip(real, gradient)]
    return best, best_bound, iterations


def fixed_rows(rows, forced, forbidden, surcharge, exclusion):
    """The distances of Optimisation.Routing.BranchBound.fixed_distance:
    each leg lengthened by nothing if its edge is forced, `exclusion` if
    its edge is forbidden and not forced, and `surcharge` otherwise."""
    size = len(rows)

    def extra(u, v):
        edge = (min(u, v), max(u, v))
        if edge in forced:
            return 0
        return exclusion if edge in forbidden else surcharge

    return [[rows[u][v] + extra(u, v) for v in range(size)] for u in range(size)]


def branch(rows, upper, surcharge, exclusion):
    """A certificate of Optimisation.Routing.BranchBound.certifies that no
    tour is shorter than `upper`, by depth-first branch and bound over
    1-trees, and the number of nodes searched. A node with forced and
    forbidden edges is a leaf `("bound", multipliers)` once subgradient
    optimisation, started from its parent's multipliers, finds a
    Held-Karp bound of the fixed distances reaching `upper` plus the
    surcharge of the legs whose edges are not forced. Otherwise it
    branches on an edge of the lightest 1-tree that is not forced and
    meets a city of degree above two, the heaviest such edge under the
    node's weights: `("branch", edge, without, with)`. A node whose
    1-tree is a tour shorter than `upper` stops the search."""
    size = len(rows)
    nodes = [0]

    def node(forced, forbidden, start):
        nodes[0] += 1
        fixed = fixed_rows(rows, forced, forbidden, surcharge, exclusion)
        target = upper + surcharge * (size - len(forced))
        multipliers, value, _ = subgradient(fixed, target, start=start)
        if value >= target:
            return ("bound", multipliers)
        weights = symmetric_weights(fixed, multipliers)
        _, degrees, edges = one_tree(weights)
        free = [e for e in edges if e not in forced]
        crowded = [e for e in free if degrees[e[0]] > 2 or degrees[e[1]] > 2]
        if not crowded:
            raise ValueError(f"a 1-tree under fixings is a tour shorter than {upper}")
        edge = max(crowded, key=lambda e: weights[e[0]][e[1]])
        without = node(forced, forbidden | {edge}, multipliers)
        within = node(forced | {edge}, forbidden, multipliers)
        return ("branch", edge, without, within)

    return node(frozenset(), frozenset(), None), nodes[0]


def fixing_tree(tree, surcharge, exclusion, indent):
    """The lines of a Graded term of type `fixing_tree` for a certificate
    of `branch`, at the given indentation."""
    pad = " " * indent
    if tree[0] == "bound":
        values = [str(p) for p in tree[1]]
        chunks = [values[k:k + 16] for k in range(0, len(values), 16)]
        lines = [f"{pad}(Bound {surcharge} {exclusion}"]
        for index, chunk in enumerate(chunks):
            opening = "[" if index == 0 else " "
            closing = "])" if index == len(chunks) - 1 else ";"
            lines.append(f"{pad}  {opening}" + "; ".join(chunk) + closing)
        return lines
    _, (u, v), without, within = tree
    lines = [f"{pad}(Branch ({u}, {v})"]
    lines += fixing_tree(without, surcharge, exclusion, indent + 2)
    lines += fixing_tree(within, surcharge, exclusion, indent + 2)
    lines[-1] += ")"
    return lines


def leaves(tree):
    return 1 if tree[0] == "bound" else leaves(tree[2]) + leaves(tree[3])


NUMBERS = ("zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen "
           "fifteen sixteen seventeen eighteen nineteen").split()
TENS = "_ _ twenty thirty forty fifty sixty seventy eighty ninety".split()


def words(number):
    """A number below a hundred in words, as library prose writes it."""
    if number < 20:
        return NUMBERS[number]
    if number < 100:
        tens, units = divmod(number, 10)
        return TENS[tens] + ("" if units == 0 else "-" + NUMBERS[units])
    return str(number)


def wrapped(text, indent=""):
    return [indent + "/// " + line
            for line in textwrap.wrap(text, 72 - len(indent), break_long_words=False, break_on_hyphens=False)]


def matrix(name, rows):
    lines = [f"def {name} : list (list ℕ) where", f"  {name} ="]
    for index, row in enumerate(rows):
        opening = "    [" if index == 0 else "     "
        closing = "]" if index == len(rows) - 1 else ";"
        lines.append(opening + "[" + "; ".join(str(entry) for entry in row) + "]" + closing)
    return lines


def numbers(name, values):
    lines = [f"def {name} : list ℕ where", f"  {name} ="]
    chunks = [values[k:k + 16] for k in range(0, len(values), 16)]
    for index, chunk in enumerate(chunks):
        opening = "    [" if index == 0 else "     "
        closing = "]" if index == len(chunks) - 1 else ";"
        lines.append(opening + "; ".join(str(value) for value in chunk) + closing)
    return lines


def checked_solution(rows, values, capacity, text):
    """The cost of the routes of a CVRPLIB solution, after checking that they
    serve every customer once within the capacity; its recorded cost must
    agree."""
    found = routes(text)
    customers = sorted(c for route in found for c in route)
    if customers != list(range(1, len(rows))):
        raise ValueError("the solution does not serve every customer exactly once")
    if any(sum(values[c] for c in route) > capacity for route in found):
        raise ValueError("a route of the solution exceeds the capacity")
    total = sum(cost(rows, [0] + route) for route in found)
    recorded = [line.split()[1] for line in text.splitlines() if line.lower().startswith("cost")]
    if recorded and int(recorded[0]) != total:
        raise ValueError(f"the solution records cost {recorded[0]}, its routes cost {total}")
    return total, len(found)


def vehicle_theory(module, name, header, rows, values, optimum, vehicles, data):
    capacity = int(header["CAPACITY"])
    n = len(rows)
    instance = header["NAME"]
    lines = wrapped(
        f"CVRPLIB's `{instance}`: {words(n - 1)} customers served from a depot, and the least cost "
        f"of serving them, certified by branch and cut.")
    lines.append("///")
    lines += wrapped(
        "The instance and its best known solution are fetched by `bench/fetch.py` from the "
        "hash-pinned manifest `bench/corpora/optimisation-cvrplib.json`, and this theory is "
        "written by `bench/tsplib.py`; the table records the SHA-256 of the instance file. "
        "Cities are numbered from `0`, the depot, one less than in the file. The model lets "
        "any number of vehicles serve the customers.")
    lines.append("///")
    lines += wrapped(
        f"The `vehicle_routing` method "
        f"([`theory@Optimisation.Routing.Reflection.VehicleRouting`]) proves the optimum "
        f"{optimum} ([`{name}_optimum`]), the cost of the best known solution, of {words(vehicles)} "
        f"routes. Its untrusted search finds routes by the savings method of Clarke and Wright, "
        f"improved by exchanges of customers between routes and by 2-opt and Or-opt moves on "
        f"each route, then rounded capacity cuts and a branch and bound tree showing that no "
        f"fleet costs less. The kernel checks that the routes serve every customer within the "
        f"capacity at a cost of {optimum}, that each cut is valid and that the tree covers the "
        f"linear relaxation with the cuts ([`theory@Optimisation.Routing.Capacity`]).")
    lines += [
        f"theory {module} where",
        "",
        "import Arithmetic.Natural.Addition",
        "import Arithmetic.Natural.Algebra",
        "open import Arithmetic.Natural.Basic",
        "open import Data.List.Basic",
        "open import Data.List.Enumeration",
        "import Data.Maybe.Basic",
        "open import Optimisation.Basic",
        "import Optimisation.Integer.Reflection as Evidence",
        "open import Optimisation.Routing.Model",
        "open import Optimisation.Routing.Reflection.VehicleRouting",
        "",
    ]
    lines += data
    lines += [
        "",
        f"/// The distance function of [`{name}`].",
        f"def {name}_distance : ℕ → ℕ → ℕ where",
        f"  {name}_distance = table_distance {name}",
        "",
        f"/// The demands of the cities of [`{name}`], the depot `0` demanding nothing,",
        f"/// for vehicles of capacity {capacity}.",
    ]
    lines += numbers(f"{name}_demands", values)
    lines += [
        "",
        f"/// The demand function of [`{name}_demands`].",
        f"def {name}_demand : ℕ → ℕ where",
        f"  {name}_demand = table_demand {name}_demands",
        "",
    ]
    lines += wrapped(
        f"The least cost of routes from the depot serving the customers of `{instance}` within "
        f"the capacity {capacity} is {optimum}.")
    lines += [
        f"theorem {name}_optimum:",
        f"  shows optimum (vehicle_routing {n} {name}_distance {name}_demand {capacity}) {optimum}",
        "by vehicle_routing",
    ]
    if sum(values) > capacity:
        lines += [
            "",
            "/// Forged routes are refused: a single vehicle carrying every customer",
            "/// exceeds the capacity, whatever the budget.",
            f"example {name}_single_route_refused:",
            f"  shows ¬certifies ({n}, {name}_distance, {name}_demand, {capacity}, Budget {optimum})",
            f"    ([[1 ..< {n}]], [], Evidence.Refutes [])",
            "by compute",
        ]
    return lines


def travelling_theory(module, name, header, rows, optimum, data):
    n = len(rows)
    instance = header["NAME"]
    kind = header["EDGE_WEIGHT_TYPE"]
    described = "explicit" if kind == "EXPLICIT" else f"`{kind}`"
    lines = wrapped(
        f"TSPLIB's `{instance}`, {words(n)} cities with {described} distances, and its optimum "
        f"{optimum}, certified by branch and bound.")
    lines.append("///")
    lines += wrapped(
        "The instance and its optimal tour file are fetched by `bench/fetch.py` from the "
        "hash-pinned manifest `bench/corpora/optimisation-tsplib.json`, and this theory is "
        "written by `bench/tsplib.py`, which rounds the distances exactly as TSPLIB prescribes; "
        "the table records the SHA-256 of the instance file. Cities are numbered from `0`, one "
        "less than in TSPLIB.")
    lines.append("///")
    lines += wrapped(
        f"The `tsp` method ([`theory@Optimisation.Routing.Reflection.Travelling`]) proves the "
        f"optimum {optimum} ([`{name}_optimum`]), the length of TSPLIB's optimal tour. Its "
        f"untrusted search improves the nearest-neighbour tour by 2-opt and Or-opt moves, then "
        f"searches by branch and bound over 1-trees for a tour of length {optimum} and a tree of "
        f"edge fixings whose leaves carry Held–Karp bounds. The kernel checks the tour by the "
        f"permutation test and its length, and the tree by evaluating the bound at each leaf "
        f"([`theory@Optimisation.Routing.BranchBound`]).")
    lines += [
        f"theory {module} where",
        "",
        "import Arithmetic.Natural.Addition",
        "import Arithmetic.Natural.Algebra",
        "open import Arithmetic.Natural.Basic",
        "open import Data.List.Basic",
        "open import Data.List.Enumeration",
        "import Data.Maybe.Basic",
        "open import Optimisation.Basic",
        "import Optimisation.Routing.BranchBound as BranchBound",
        "open import Optimisation.Routing.Model",
        "open import Optimisation.Routing.Reflection.Travelling",
        "",
    ]
    lines += data
    lines += [
        "",
        f"/// The distance function of [`{name}`].",
        f"def {name}_distance : ℕ → ℕ → ℕ where",
        f"  {name}_distance = table_distance {name}",
        "",
        f"/// The optimum of the travelling salesman problem of `{instance}` is {optimum}.",
        f"theorem {name}_optimum:",
        f"  shows optimum (travelling_salesman {n} {name}_distance) {optimum}",
        "by tsp",
        "",
        "/// A forged bound is refused: the Held–Karp bound for zero multipliers,",
        "/// with no fixings, falls short of the optimum.",
        f"example {name}_bound_refused:",
        f"  shows ¬certifies ({n}, {name}_distance, Holds (Feasible [0 ..< {n}] {optimum}))",
        f"    ([], BranchBound.Bound 0 0 (replicate {n} 0))",
        "by compute",
    ]
    return lines


def main(arguments):
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("instance")
    parser.add_argument("name")
    parser.add_argument("--theory")
    parser.add_argument("--tour")
    parser.add_argument("--solution")
    parser.add_argument("--branch", action="store_true")
    options = parser.parse_args(arguments)
    data = read(options.instance)
    header, sections = parse(data.decode("ascii"))
    rows = table(header, sections)
    name = options.name
    digest = hashlib.sha256(data).hexdigest()
    vehicles = "DEMAND_SECTION" in sections
    library = "CVRPLIB" if vehicles else "TSPLIB"
    if header["EDGE_WEIGHT_TYPE"] == "EXPLICIT":
        kind = "given explicitly"
    else:
        kind = f"of type `{header['EDGE_WEIGHT_TYPE']}`, rounded as TSPLIB 95 prescribes"
    comment = header.get("COMMENT", "")
    if comment.startswith("(") and comment.endswith(")"):
        comment = comment[1:-1]
    comment = f" ({comment})" if comment else ""
    text = (f"The distances of {library}'s `{header['NAME']}`{comment}: {len(rows)} cities "
            f"with distances {kind}. Row `i` holds the distances from city `i`, the "
            f"node `i + 1` of the file. Written by `bench/tsplib.py` from the instance "
            f"file of SHA-256 `{digest}`.")
    definition = wrapped(text) + matrix(name, rows)
    values = demands(header, sections) if vehicles else None
    if options.theory:
        if vehicles:
            if not options.solution:
                parser.error("--theory for a vehicle routing instance takes its --solution")
            optimum, count = checked_solution(rows, values, int(header["CAPACITY"]),
                                              read(options.solution).decode("ascii"))
            lines = vehicle_theory(options.theory, name, header, rows, values, optimum,
                                   count, definition)
        else:
            if not options.tour:
                parser.error("--theory for a travelling salesman instance takes its --tour")
            cities = tour(read(options.tour).decode("ascii"))
            if sorted(cities) != list(range(len(rows))):
                raise ValueError("the tour does not visit every city exactly once")
            lines = travelling_theory(options.theory, name, header, rows,
                                      cost(rows, cities), definition)
        print("\n".join(lines))
        return
    print("\n".join(definition))
    if vehicles:
        print()
        print(f"/// The demands of the cities of [`{name}`], the depot `0` demanding nothing,")
        print(f"/// for vehicles of capacity {header['CAPACITY']}.")
        print("\n".join(numbers(f"{name}_demands", values)))
    if options.solution:
        found = routes(read(options.solution).decode("ascii"))
        total = sum(cost(rows, [0] + route) for route in found)
        print(f"{len(found)} routes cost {total}", file=sys.stderr)
    if options.tour:
        cities = tour(read(options.tour).decode("ascii"))
        start = cities.index(0)
        cities = cities[start:] + cities[:start]
        print()
        print(f"/// The stops after city `0` of the tour of [`{name}`] in the tour file")
        print(f"/// of SHA-256 `{hashlib.sha256(read(options.tour)).hexdigest()}`.")
        print(f"def {name}_tour_stops : list ℕ where")
        print(f"  {name}_tour_stops = [" + "; ".join(str(city) for city in cities[1:]) + "]")
        print(f"tour of {len(cities)} cities costs {cost(rows, cities)}", file=sys.stderr)
    if options.branch:
        if not options.tour:
            parser.error("--branch takes the tour to prove optimal with --tour")
        upper = cost(rows, cities)
        biggest = max(max(row) for row in rows)
        surcharge, exclusion = 2 * biggest, len(rows) * biggest
        tree, nodes = branch(rows, upper, surcharge, exclusion)
        print()
        print(f"/// A certificate that no tour of [`{name}`] is shorter than {upper}: branch")
        print(f"/// and bound over 1-trees by `bench/tsplib.py`, with surcharge {surcharge}")
        print(f"/// and exclusion {exclusion}.")
        print(f"def {name}_branching : fixing_tree where")
        print(f"  {name}_branching =")
        lines = fixing_tree(tree, surcharge, exclusion, 4)
        lines[0] = "    " + lines[0].strip()[1:]
        lines[-1] = lines[-1][:-1]
        for line in lines:
            print(line)
        print(f"branch and bound: {nodes} nodes, {leaves(tree)} leaves, tour {upper}",
              file=sys.stderr)


if __name__ == "__main__":
    main(sys.argv[1:])
