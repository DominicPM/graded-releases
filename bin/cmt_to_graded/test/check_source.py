"""Compare the checked source theory, after inlining its names, with the Typedtree export."""

import re
import sys
from pathlib import Path


def tokens(expression):
    return re.findall(r'"(?:[^"\\]|\\.)*"|[][();]|[^\s\[\]();"]+', expression)


def checked_expression(source):
    declarations = {}
    for paragraph in re.split(r"\n\s*\n", source):
        match = re.search(
            r"^def (\w+) : term name where\s+\1 = ([\s\S]+)$",
            paragraph,
            re.MULTILINE,
        )
        if match:
            declarations[match[1]] = tokens(match[2])

    def expand(name, ancestors):
        if name in ancestors:
            raise ValueError(f"cyclic source declaration {name}")
        for token in declarations[name]:
            if token in declarations:
                yield "("
                yield from expand(token, ancestors | {name})
                yield ")"
            else:
                yield token

    return list(expand("merge_uniq_export", set()))


export = Path(sys.argv[1]).read_text().split("\n", 1)[1]
theory = Path(sys.argv[2]).read_text()
if tokens(export) != checked_expression(theory):
    sys.exit("the checked merge_uniq expression differs from the pinned Typedtree export")
