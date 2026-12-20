"""Write OR-Library bin packing instances as Graded definitions.

Usage: python3 -I bench/binpacking.py FILE INSTANCE ...

FILE is an OR-Library bin packing file (binpack1.txt to binpack8.txt, as
fetched by bench/fetch.py from bench/corpora/optimisation-binpacking.json).
It is untrusted data and is only parsed. Each named INSTANCE, such as
u120_00, is printed as a documented definition `INSTANCE : list ℕ` of its
item sizes in the order of the file, with the capacity, the best number of
bins the file records and the SHA-256 of FILE in its documentation.

For each instance the script also prints to standard error the number of
bins first fit decreasing uses, and the largest lower bound of Martello and
Toth that Optimisation.Packing.BinPacking proves: the capacity bound, the
threshold bound over the thresholds it tries, and the count of items larger
than half the capacity. Where the two agree, first fit decreasing is
optimal. Where they do not, the script searches for a packing into as many
bins as the lower bound and, when it finds one, prints it as a definition
`INSTANCE_packing : list (list ℕ)` for the kernel to check. The search is
untrusted: from the packing of first fit decreasing it empties the lightest
bin into a pool and puts the pool back by moves, swaps with smaller items
and exchanges between bins, each keeping every bin within the capacity.
"""

import hashlib
import random
import sys


def instances(text):
    """The instances of an OR-Library bin packing file: a count, then for
    each instance its name, a line of capacity, item count and best known
    number of bins, and one size per line."""
    lines = [line.strip() for line in text.splitlines() if line.strip()]
    count, index, result = int(lines[0]), 1, {}
    for _ in range(count):
        name = lines[index]
        capacity, items, best = (int(field) for field in lines[index + 1].split())
        sizes = []
        for line in lines[index + 2:index + 2 + items]:
            value = float(line)
            if value != int(value):
                raise ValueError(f"{name}: size {line} is not an integer")
            sizes.append(int(value))
        if len(sizes) != items:
            raise ValueError(f"{name}: expected {items} sizes")
        result[name] = (capacity, best, sizes)
        index += 2 + items
    return result


def first_fit_decreasing(capacity, sizes):
    bins = []
    for size in sorted(sizes, reverse=True):
        for content in bins:
            if sum(content) + size <= capacity:
                content.append(size)
                break
        else:
            bins.append([size])
    return bins


def lower_bound(capacity, sizes):
    def weight(threshold, size):
        if capacity < size + threshold:
            return capacity
        return size if threshold <= size else 0
    thresholds = [0] + [size for size in sizes if 2 * size <= capacity]
    threshold = max(-(-sum(weight(t, size) for size in sizes) // capacity) for t in thresholds)
    large = sum(1 for size in sizes if capacity < 2 * size)
    return max(threshold, large)


def pool_search(capacity, sizes, target, rng, steps=200000):
    """A packing into `target` bins found by emptying the lightest bin of
    the packing of first fit decreasing into a pool and putting the pool
    back, or None when `steps` changes do not empty it."""
    bins = first_fit_decreasing(capacity, sizes)
    while len(bins) > target:
        bins.sort(key=sum)
        pool = bins.pop(0)
        for _ in range(steps):
            if not pool:
                break
            item = rng.choice(pool)
            fits = [content for content in bins if sum(content) + item <= capacity]
            if fits:
                rng.choice(fits).append(item)
                pool.remove(item)
                continue
            content = rng.choice(bins)
            index = rng.randrange(len(content))
            if content[index] < item and sum(content) - content[index] + item <= capacity:
                pool.append(content[index])
                content[index] = item
                pool.remove(item)
                continue
            other = rng.choice(bins)
            if other is content:
                continue
            place = rng.randrange(len(other))
            if (sum(content) - content[index] + other[place] <= capacity and
                    sum(other) - other[place] + content[index] <= capacity):
                content[index], other[place] = other[place], content[index]
        if pool:
            return None
    return bins


def packing(capacity, sizes, target, attempts=100):
    """A packing into `target` bins by repeated pool searches with a fixed
    seed, each checked here before it is returned, or None."""
    rng = random.Random(0)
    for _ in range(attempts):
        bins = pool_search(capacity, sizes, target, rng)
        if bins is not None:
            assert sorted(size for content in bins for size in content) == sorted(sizes)
            assert len(bins) == target and all(sum(content) <= capacity for content in bins)
            return sorted((sorted(content, reverse=True) for content in bins), reverse=True)
    return None


def print_packing(name, bins):
    """Print a packing as a definition, several bins to a line."""
    print(f"/// A packing of [`{name}`] into {len(bins)} bins, found by the untrusted")
    print(f"/// search of `bench/binpacking.py`.")
    print(f"def {name}_packing : list (list ℕ) where")
    print(f"  {name}_packing =")
    lines, line = [], ""
    for content in bins:
        piece = "[" + "; ".join(str(size) for size in content) + "]"
        if line and len(line) + len(piece) + 2 > 72:
            lines.append(line)
            line = ""
        line = piece if not line else line + "; " + piece
    lines.append(line)
    print("    [" + ";\n     ".join(lines) + "]")
    print()


def main(arguments):
    if len(arguments) < 2:
        sys.exit(__doc__)
    with open(arguments[0], "rb") as stream:
        data = stream.read()
    digest = hashlib.sha256(data).hexdigest()
    table = instances(data.decode("ascii"))
    for name in arguments[1:]:
        capacity, best, sizes = table[name]
        print(f"/// The {len(sizes)} item sizes of the OR-Library bin packing instance")
        print(f"/// `{name}`, for bins of capacity {capacity}; the file records {best} bins as")
        print(f"/// the best known. Written by `bench/binpacking.py` from the file of SHA-256")
        print(f"/// `{digest}`.")
        print(f"def {name} : list ℕ where")
        print(f"  {name} =")
        rows = [sizes[k:k + 20] for k in range(0, len(sizes), 20)]
        for index, row in enumerate(rows):
            opening = "    [" if index == 0 else "     "
            closing = "]" if index == len(rows) - 1 else ";"
            print(opening + "; ".join(str(size) for size in row) + closing)
        print()
        bins = first_fit_decreasing(capacity, sizes)
        bound = lower_bound(capacity, sizes)
        print(f"{name}: first fit decreasing {len(bins)} bins, lower bound "
              f"{bound}, best known {best}", file=sys.stderr)
        if bound < len(bins):
            found = packing(capacity, sizes, bound)
            if found is None:
                print(f"{name}: no packing into {bound} bins found", file=sys.stderr)
            else:
                print_packing(name, found)


if __name__ == "__main__":
    main(sys.argv[1:])
