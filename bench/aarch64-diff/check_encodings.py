#!/usr/bin/env python3
"""Cross-check the encodings of a corpus against AARCHMRS and LLVM.

Usage: check_encodings.py AARCHMRS_DIR CASES EXPECTED [--update]

Every case in CASES is preceded by a comment listing each code word with the
mnemonic the generator meant it to be. For each distinct word this checks:

1. Instructions.json from AARCHMRS decodes the word to exactly one A64
   encoding, the word respects that encoding's should-be bits, and the
   intended mnemonic is the encoding's or one of its aliases'.
2. The LLVM toolchain (Apple clang's integrated assembler and llvm-objdump)
   disassembles the word to that mnemonic or an alias of it, and assembling
   the disassembly gives the same word back.

The decoded encoding and LLVM's disassembly of every word, with the versions
of AARCHMRS and the toolchain, are compared with the pinned expectations in
EXPECTED; --update rewrites them instead.
"""

import json
import os
import re
import subprocess
import sys
import tempfile


def load_encodings(aarchmrs):
    """The A64 leaf encodings: (name, mnemonics, fixed mask, fixed value,
    should-be mask, should-be value)."""
    with open(os.path.join(aarchmrs, "Instructions.json")) as stream:
        document = json.load(stream)
    version = document["_meta"]["version"]
    a64 = next(node for node in document["instructions"] if node["name"] == "A64")
    leaves = []

    def constraint(node):
        mask = value = should_mask = should_value = 0
        for field in (node.get("encoding") or {}).get("values", []):
            start = field["range"]["start"]
            width = field["range"]["width"]
            pattern = field["value"]["value"].strip("'")
            should = field["should_be_mask"]["value"].strip("'")
            assert len(pattern) == width and len(should) == width, node["name"]
            for i, (bit, should_bit) in enumerate(zip(pattern, should)):
                position = start + width - 1 - i
                if should_bit == "1":
                    should_mask |= 1 << position
                    if bit in "01":
                        should_value |= int(bit) << position
                elif bit in "01":
                    mask |= 1 << position
                    value |= int(bit) << position
        return mask, value, should_mask, should_value

    def mnemonic(assembly):
        """The leading literal text of an assembly template, up to its first
        rule reference, lowercased: "add", "b." and so on."""
        text = ""
        for symbol in assembly["symbols"]:
            if symbol["_type"] != "Instruction.Symbols.Literal":
                break
            text += symbol["value"]
        return text.lower()

    def named_fields(node):
        return {field["name"]: (field["range"]["start"], field["range"]["width"])
                for field in (node.get("encoding") or {}).get("values", [])
                if field.get("name")}

    def walk(node, mask, value, should_mask, should_value, fields, conditions):
        m, v, sm, sv = constraint(node)
        mask, value = mask | m, value | v
        should_mask, should_value = should_mask | sm, should_value | sv
        fields = {**fields, **named_fields(node)}
        conditions = conditions + [(node.get("condition"), fields)]
        if node["_type"] == "Instruction.Instruction":
            names = {mnemonic(node["assembly"])}
            for child in node.get("children") or []:
                if child["_type"] == "Instruction.InstructionAlias":
                    names.add(mnemonic(child["assembly"]))
            leaves.append((node["name"], names, mask, value, should_mask, should_value, conditions))
        for child in node.get("children") or []:
            if child["_type"] != "Instruction.InstructionAlias":
                walk(child, mask, value, should_mask, should_value, fields, conditions)

    walk(a64, 0, 0, 0, 0, {}, [])
    return version, leaves


def pattern_matches(bits, pattern):
    return len(bits) == len(pattern) and all(p in ("x", b) for b, p in zip(bits, pattern))


def evaluate(expression, word, fields):
    """Evaluate an encoding condition of Instructions.json on a word. Feature
    tests are true: the check is of encodings, not of a configuration."""
    if expression is None:
        return True
    kind = expression["_type"]
    if kind == "AST.Bool":
        return expression["value"]
    if kind == "AST.Function":
        return True
    if kind == "AST.UnaryOp" and expression["op"] == "!":
        return not evaluate(expression["expr"], word, fields)
    if kind == "AST.BinaryOp":
        op = expression["op"]
        if op == "&&":
            return evaluate(expression["left"], word, fields) and \
                evaluate(expression["right"], word, fields)
        if op == "||":
            return evaluate(expression["left"], word, fields) or \
                evaluate(expression["right"], word, fields)
        left = expression["left"]
        assert left["_type"] == "AST.Identifier", left
        start, width = fields[left["value"]]
        bits = format((word >> start) & ((1 << width) - 1), f"0{width}b")
        right = expression["right"]
        if right["_type"] == "AST.Set":
            patterns = [item["value"].strip("'") for item in right["values"]]
        else:
            patterns = [right["value"].strip("'")]
        found = any(pattern_matches(bits, pattern) for pattern in patterns)
        if op in ("==", "IN"):
            return found
        if op == "!=":
            return not found
    raise ValueError(f"unknown condition {expression}")


def decode(leaves, word):
    return [leaf for leaf in leaves
            if word & leaf[2] == leaf[3]
            and all(evaluate(condition, word, fields) for condition, fields in leaf[6])]


def mnemonic_matches(intended, names):
    """Whether a mnemonic is one of names; a conditional branch "b.cond"
    matches the template "b."."""
    if intended.endswith(".cond"):
        intended = intended[: -len("cond")]
    if re.fullmatch(r"b\.[a-z]{2}", intended):
        intended = "b."
    return intended in names


def toolchain_version():
    clang = subprocess.run(["clang", "--version"], capture_output=True, text=True, check=True)
    objdump = subprocess.run(["objdump", "--version"], capture_output=True, text=True, check=True)
    return clang.stdout.splitlines()[0], objdump.stdout.splitlines()[0].strip()


def assemble(lines, directory):
    """Assemble lines of A64 assembly; return the object's words in order."""
    source = os.path.join(directory, "words.s")
    target = os.path.join(directory, "words.o")
    with open(source, "w") as stream:
        stream.write(".text\n")
        for line in lines:
            stream.write(f"  {line}\n")
    subprocess.run(["clang", "-c", "-x", "assembler", "-target", "arm64-apple-macos",
                    "-march=armv9.4-a", "-o", target, source], check=True)
    return disassemble(target)


PC_RELATIVE = re.compile(r"^(adrp?|b|bl|b\.\w+|cbn?z|tbn?z) (.*?)(0x[0-9a-f]+)(?: <[^>]*>)?$")


def relative(text, address):
    """Rewrite the absolute target LLVM prints for a PC-relative instruction
    as the immediate offset it encodes, "b #0x10" or "adrp x0, #-0x1000", so
    that the text does not depend on where the word sits."""
    match = PC_RELATIVE.match(text)
    if not match:
        return text
    origin = address & ~0xFFF if match.group(1) == "adrp" else address
    offset = (int(match.group(3), 16) - origin) & (2**64 - 1)
    if offset >= 2**63:
        offset -= 2**64
    sign = "-" if offset < 0 else ""
    return f"{match.group(1)} {match.group(2)}#{sign}{abs(offset):#x}"


def disassemble(target):
    """The (word, text) pairs of an object's text section."""
    result = subprocess.run(["objdump", "-d", "--mattr=+v9.4a", target],
                            capture_output=True, text=True, check=True)
    pairs = []
    for line in result.stdout.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*)$", line)
        if match:
            address = int(match.group(1), 16)
            text = re.sub(r"\s+", " ", match.group(3).split("//")[0].split(";")[0]).strip()
            pairs.append((int(match.group(2), 16), relative(text, address)))
    return pairs


def read_intended(cases):
    """Map each word to the set of mnemonics the generator meant by it."""
    intended = {}
    with open(cases) as stream:
        for line in stream:
            if line.startswith("# encodings "):
                for item in line.split()[2:]:
                    word, name = item.split(":", 1)
                    intended.setdefault(int(word, 16), set()).add(name)
    return intended


def main():
    if len(sys.argv) not in (4, 5) or (len(sys.argv) == 5 and sys.argv[4] != "--update"):
        sys.exit(__doc__)
    aarchmrs, cases, expected = sys.argv[1:4]
    update = len(sys.argv) == 5
    version, leaves = load_encodings(aarchmrs)
    intended = read_intended(cases)
    words = sorted(intended)
    problems = []

    decoded = {}
    for word in words:
        matches = decode(leaves, word)
        if len(matches) != 1:
            problems.append(f"{word:08x}: Instructions.json gives {len(matches)} encodings: "
                            + " ".join(leaf[0] for leaf in matches))
            continue
        name, names, _, _, should_mask, should_value, _ = matches[0]
        decoded[word] = (name, names)
        if word & should_mask != should_value:
            problems.append(f"{word:08x}: breaks the should-be bits of {name}")
        for meant in intended[word]:
            if not mnemonic_matches(meant, names):
                problems.append(f"{word:08x}: meant as {meant}, but {name} is "
                                + "/".join(sorted(names)))

    with tempfile.TemporaryDirectory() as directory:
        listing = assemble([f".inst 0x{word:08x}" for word in words], directory)
        if [word for word, _ in listing] != words:
            sys.exit("check_encodings: the object does not hold the words in order")
        texts = {word: text for word, text in listing}
        readable = {word for word in words if not texts[word].startswith((".inst", "<unknown>"))}
        round_trip = assemble([texts[word] if word in readable else f".inst 0x{word:08x}"
                               for word in words], directory)
        for word, (back, _) in zip(words, round_trip):
            if back != word:
                problems.append(f"{word:08x}: LLVM disassembles it as \"{texts[word]}\", "
                                f"which assembles to {back:08x}")
    for word in words:
        text = texts[word]
        # Apple's syntax puts a vector arrangement on the mnemonic: "add.4s".
        llvm_mnemonic = re.sub(r"\.\d*[bhsdq]$", "", text.split(" ")[0].lower())
        if word in decoded and not text.startswith(".inst"):
            names = decoded[word][1]
            if not mnemonic_matches(llvm_mnemonic, names) and llvm_mnemonic not in intended[word]:
                problems.append(f"{word:08x}: LLVM says {llvm_mnemonic}, "
                                f"Instructions.json says {'/'.join(sorted(names))}")

    clang, objdump = toolchain_version()
    lines = [
        f"# AARCHMRS {version['ref']} build {version['build']}",
        f"# {clang}",
        f"# objdump: {objdump}",
    ]
    for word in words:
        name = decoded.get(word, ("?",))[0]
        lines.append(f"{word:08x} {name} {texts[word]}")
    text = "\n".join(lines) + "\n"

    if update:
        with open(expected, "w") as stream:
            stream.write(text)
    else:
        with open(expected) as stream:
            pinned = stream.read()
        if pinned != text:
            problems.append(f"the encodings differ from {expected}; rerun with --update "
                            "after reviewing the difference")
    for problem in problems:
        print(problem)
    print(f"check_encodings: {len(words)} words, {len(problems)} problems")
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
