"""First-order values for the codegen corpus's differential test.

An export report gives each binding's source type as text such as
`fun(nat, fun(Data.List.Basic.list(α), Data.List.Basic.list(α)))`. This
module parses that text, decides whether every argument and the result are
first-order data that the test can generate and print, generates
deterministic pseudo-random arguments, and writes each value three ways: as
an OCaml expression, as a Rust expression, and in Graded's own notation, which
is also what each native client prints of a result, so that the kernel can
check the printed line. Type variables are instantiated at ℕ: a function
without a dictionary argument is parametric in them.

Besides the types every target presents natively, a closed datatype is
supported once `Universe.datatype` has found its constructors in the report
and its declarations in the generated OCaml interface and Rust crate.
"""
import random
import re
import typing

FUNCTION = "fun"
NATURAL = "nat"
BOOLEAN = "Data.Boolean.Basic.bool"
LIST = "Data.List.Basic.list"
MAYBE = "Data.Maybe.Basic.maybe"
PRODUCT = "Prelude.Product.product"
CHARACTER = "Data.Char.Basic.char"
WORD = "Data.Word.Type.word"
DIMENSION = "Sets.Finite.Dimension.dimension"
# The widths at which the type variables indexing words are instantiated,
# in order of appearance.
WIDTHS = (8, 16, 32)
# The types every target presents as its own, by a selected mapping or a carrier.
NATIVE = (NATURAL, BOOLEAN, LIST, MAYBE, PRODUCT, CHARACTER)
# Characters are generated from these, letters and digits mostly.
CHARACTERS = "abcxyzABCXYZ0189 _éλ€"
# Recursive datatype values are this deep at most.
DEPTH = 3


class Type(typing.NamedTuple):
    head: str
    arguments: tuple = ()

    def __str__(self):
        if not self.arguments:
            return self.head
        return f"{self.head}({', '.join(map(str, self.arguments))})"

    @property
    def variable(self):
        # Constants are qualified or primitive; a type variable is neither.
        return ("." not in self.head and self.head not in (FUNCTION, NATURAL) and not self.head.isdigit()
                and not self.arguments)

    @property
    def variables(self):
        """The type variables occurring in the type."""
        return {self.head} if self.variable else set().union(*(argument.variables for argument in self.arguments))


def mentions(type_, head):
    """Whether the type constant `head` occurs in `type_`."""
    return type_.head == head or any(mentions(argument, head) for argument in type_.arguments)


def parse_type(text):
    """The type that an export report writes as `text`."""
    position = 0

    def parse():
        nonlocal position
        start = position
        while position < len(text) and text[position] not in "(), ":
            position += 1
        head = text[start:position]
        if not head:
            raise ValueError(f"no type at {start} in {text!r}")
        arguments = []
        if position < len(text) and text[position] == "(":
            position += 1
            while True:
                arguments.append(parse())
                if text.startswith(", ", position):
                    position += 2
                elif text.startswith(")", position):
                    position += 1
                    break
                else:
                    raise ValueError(f"unexpected {text[position:position + 1]!r} at {position} in {text!r}")
        return Type(head, tuple(arguments))

    parsed = parse()
    if position != len(text):
        raise ValueError(f"trailing text at {position} in {text!r}")
    return parsed


def signature(type_):
    """The argument types and the result type of a curried function type."""
    arguments = []
    while type_.head == FUNCTION:
        arguments.append(type_.arguments[0])
        type_ = type_.arguments[1]
    return arguments, type_


def substitute(type_, assignment):
    """`type_` with its type variables replaced by `assignment`, ℕ by default."""
    if type_.variable:
        return assignment.get(type_.head, Type(NATURAL))
    return Type(type_.head, tuple(substitute(argument, assignment) for argument in type_.arguments))


def instantiate(type_):
    """`type_` with every type variable instantiated: one indexing words, as the argument
    of a word type or of a dimension, at a width of WIDTHS, and any other at ℕ."""
    widths = {}

    def visit(type_):
        if type_.head in (WORD, DIMENSION) and type_.arguments[0].variable:
            widths.setdefault(type_.arguments[0].head, Type(str(WIDTHS[min(len(widths), len(WIDTHS) - 1)])))
        for argument in type_.arguments:
            visit(argument)

    visit(type_)
    return substitute(type_, widths)


def width(type_):
    """The width of a word or dimension type at a numeral, or None."""
    if type_.head in (WORD, DIMENSION) and type_.arguments[0].head.isdigit():
        return int(type_.arguments[0].head)
    return None


class Datatype(typing.NamedTuple):
    """A closed source datatype with its native declarations."""
    head: str
    parameters: tuple
    # Each constructor's source constant and schematic field types.
    constructors: tuple
    # The OCaml module path, below Graded, and each constructor's name.
    ocaml_path: tuple
    ocaml_constructors: tuple
    # The Rust type path and each variant's name and field types, a link
    # field's as a LinkField.
    rust_path: str
    rust_variants: tuple
    # For a record, its one constructor's field labels in each target, which
    # follow the source's field order; None for a variant type.
    ocaml_labels: typing.Optional[tuple] = None
    rust_labels: typing.Optional[tuple] = None

    def fields(self, type_):
        """Each constructor's field types at the instance `type_`."""
        assignment = dict(zip(self.parameters, type_.arguments))
        return [[substitute(field, assignment) for field in fields] for _, fields in self.constructors]

    def nested(self, field):
        """Whether every occurrence of the datatype in `field` lies within a
        list or an optional value, which can be empty, as a rose tree's
        children do."""
        if not mentions(field, self.head):
            return True
        if field.head in (LIST, MAYBE):
            return True
        if field.head == PRODUCT:
            return all(self.nested(argument) for argument in field.arguments)
        return False

    def base(self, index):
        """Whether the constructor at `index` builds a value without another
        value of the datatype: none of its fields mentions the datatype, or
        each one mentions it only within a container that can be empty."""
        return all(self.nested(field) for field in self.constructors[index][1])


def normalise(name):
    return name.replace("_", "").lower()


def ocaml_declarations(interface):
    """Each variant and record type of an OCaml interface: (module path, name, parameter count,
    constructor names, field labels), a variant's labels None and a record's constructors empty;
    and the path below Graded of each value taking the unit, as a computed constant does. A
    module placed in parts, each declared before the rest of it as a module of its own that the
    next part includes, is read as the one module the last part is named after."""
    text = re.sub(r"\(\*.*?\*\)", " ", interface, flags=re.S)
    tokens = re.findall(r"\(\s*'\w+(?:\s*,\s*'\w+)*\s*\)|'\w+|[A-Za-z_][\w']*|->|[|=*:(){}\[\];,.]", text)
    stops = {"type", "val", "module", "end", "and", "external", "exception", "include", "open"}
    declarations, thunks, path, position = [], [], [], 0
    # The modules declared so far, by printed path, and the module each
    # included part belongs to.
    modules, parts = set(), {}
    while position < len(tokens):
        token = tokens[position]
        if token == "module" and position + 3 < len(tokens) and tokens[position + 3] == "sig":
            path.append(tokens[position + 1])
            modules.add(tuple(path))
            position += 4
        elif token == "end":
            path = path[:-1]
            position += 1
        elif token in ("struct", "sig"):
            # An anonymous structure or signature, such as the one an
            # `include module type of struct include M end` names, declares
            # nothing of its own here: skip to its end. Its M is an earlier
            # part of the enclosing module, named from the innermost scope
            # that holds it.
            if tokens[position - 4:position] == ["include", "module", "type", "of"] \
                    and tokens[position + 1:position + 2] == ["include"]:
                end = tokens.index("end", position)
                included = tuple(tokens[position + 2:end:2])
                for depth in range(len(path) - 1, -1, -1):
                    if tuple(path[:depth]) + included in modules:
                        parts[tuple(path[:depth]) + included] = tuple(path)
                        break
            depth = 0
            while True:
                depth += tokens[position] in ("struct", "sig")
                depth -= tokens[position] == "end"
                position += 1
                if depth == 0:
                    break
        elif token in ("type", "and") and position + 2 < len(tokens):
            position += 2 if tokens[position + 1] == "nonrec" else 1
            parameters = len(re.findall(r"'\w+", tokens[position])) if tokens[position].startswith(("(", "'")) else 0
            position += 1 if parameters else 0
            position += 1
            if position >= len(tokens) or tokens[position] != "=":
                continue
            start = position = position + 1
            while position < len(tokens) and tokens[position] not in stops:
                position += 1
            body = tokens[start:position]
            if body[:1] == ["{"]:
                # A record: a label precedes each colon at the outermost level.
                labels, depth = [], 0
                for item, following in zip(body, body[1:]):
                    depth += item in ("(", "[", "{")
                    depth -= item in (")", "]", "}")
                    if depth == 1 and following == ":":
                        labels.append(item)
                if depth == 1 and body[-1] == "}" and labels:
                    declarations.append((tuple(path), tokens[start - 2], parameters, (), tuple(labels)))
                continue
            if body[:1] == ["|"]:
                body = body[1:]
            if not body or not body[0][:1].isupper() or "{" in body:
                continue
            # A constructor follows a bar at the outermost level.
            constructors, depth = [body[0]], 0
            for previous, item in zip(body, body[1:]):
                depth += item in ("(", "[")
                depth -= item in (")", "]")
                if previous == "|" and depth == 0:
                    constructors.append(item)
            if all(name[:1].isupper() for name in constructors):
                declarations.append((tuple(path), tokens[start - 2], parameters, tuple(constructors), None))
        elif token == "val" and tokens[position + 2:position + 9] == [":", "Stdlib", ".", "Unit", ".", "t", "->"]:
            thunks.append((tuple(path), tokens[position + 1]))
            position += 9
        else:
            position += 1

    def logical(path):
        for _ in range(len(parts) + 1):
            prefix = next((path[:length] for length in range(len(path), 0, -1) if path[:length] in parts), None)
            if prefix is None:
                return path
            path = parts[prefix] + path[len(prefix):]
        return path
    return ([(logical(path), name, count, names, labels) for path, name, count, names, labels in declarations],
            {".".join(("Graded",) + logical(path) + (name,)) for path, name in thunks})


def split_outermost(text):
    """The comma-separated parts of `text` outside any bracket."""
    parts, depth, current = [], 0, ""
    for character in text:
        depth += character in "<([{"
        depth -= character in ">)]}"
        if character == "," and depth == 0:
            parts.append(current.strip())
            current = ""
        else:
            current += character
    return parts + [current.strip()] if current.strip() else parts


class LinkField(typing.NamedTuple):
    """A recursive field, held in the link type of the crate-root module `module`."""
    module: str


def link_module(source):
    """The name of the module of a Rust crate's links, or None if it declares none: the crate
    root declares it, under a fresh name, as a module whose `Link` is a struct over `Linked`
    values."""
    found = re.search(r"(?m)^pub mod (\w+) \{\n(?:(?:    .*)?\n)*?    pub struct Link<T: Linked>\(", source)
    return found and found.group(1)


def with_links(source, declarations):
    """The `declarations` of `rust_variants(source)` with each field of the crate's link type
    read as a LinkField. A module importing the link module spells the type `Link` unless the
    crate declares a type of that name too."""
    module = link_module(source)
    if not module:
        return declarations
    other = re.search(r"(?m)^\s*pub(?:\([\w ]+\))? (?:enum|struct) Link\b(?!<T: Linked>\()", source)
    spelling = re.compile(rf"(?:crate::)?{module}::Link<" if other else rf"(?:(?:crate::)?{module}::)?Link<")
    return [(path, name, count, tuple((variant, tuple(LinkField(module) if spelling.match(field) else field
                                                     for field in fields))
                                      for variant, fields in variants), labels)
            for path, name, count, variants, labels in declarations]


def rust_variants(source):
    """Each enum, unit struct and struct with named fields of a Rust crate: (module path, name,
    parameter count, variants with field types, field names), the field names None but for a
    struct with named fields, whose one variant is named after it. A struct with a field the
    crate alone may name is left out, since a client can neither build nor match it."""
    text = "\n".join(line for line in source.splitlines() if not line.strip().startswith(("//", "#[")))
    pattern = re.compile(r"pub(?:\([\w ]+\))?\s+mod\s+(\w+)\s*\{|pub\s+(enum|struct)\s+(\w+)(<[^{;()]*>)?\s*\{"
                         r"|pub\s+struct\s+(\w+);|[{}]")
    declarations, path, opened, depth, skip = [], [], [], 0, 0
    for match in pattern.finditer(text):
        if match.start() < skip:
            continue
        if match.group(1):
            depth += 1
            path.append(match.group(1))
            opened.append(depth)
        elif match.group(2):
            level, end = 1, match.end()
            while level:
                level += {"{": 1, "}": -1}.get(text[end], 0)
                end += 1
            skip = end
            parameters = len(split_outermost(match.group(4)[1:-1])) if match.group(4) else 0
            items = split_outermost(text[match.end():end - 1])
            if match.group(2) == "struct":
                fields = [re.fullmatch(r"pub\s+(\w+)\s*:\s*(.*)", item, flags=re.S) for item in items]
                if fields and all(fields):
                    declarations.append((tuple(path), match.group(3), parameters,
                                         ((match.group(3), tuple(field.group(2) for field in fields)),),
                                         tuple(field.group(1) for field in fields)))
                continue
            variants = []
            for variant in items:
                found = re.fullmatch(r"(\w+)\s*(?:\((.*)\))?", variant, flags=re.S)
                if not found:
                    break
                variants.append((found.group(1), tuple(split_outermost(found.group(2) or ""))))
            else:
                declarations.append((tuple(path), match.group(3), parameters, tuple(variants), None))
        elif match.group(5):
            declarations.append((tuple(path), match.group(5), 0, ((match.group(5), ()),), None))
        elif match.group(0) == "{":
            depth += 1
        else:
            if opened and opened[-1] == depth:
                opened.pop()
                path.pop()
            depth -= 1
    return declarations


def rust_parameters(source):
    """The parameter types of each public function of a Rust crate, by its path: those of the
    function, and then those of each closure it returns in turn. A function has fewer
    parameters than its Graded arity when it returns a closure, which may take several. A
    parameter of a generic callable type is followed by its bound, as `&F: Fn(&T) -> U`."""
    # Arrows are hidden so that their `>` closes no bracket.
    text = "\n".join(line for line in source.splitlines()
                     if not line.strip().startswith(("//", "#["))).replace("->", "=:")
    pattern = re.compile(r"pub(?:\([\w ]+\))?\s+mod\s+(\w+)\s*\{|pub\s+fn\s+(\w+)|[{}]")
    parameters, path, opened, depth = {}, [], [], 0
    for match in pattern.finditer(text):
        if match.group(1):
            depth += 1
            path.append(match.group(1))
            opened.append(depth)
        elif match.group(2):
            start, level = match.end(), 0
            # The parameter list follows any generic parameters.
            for end in range(start, len(text)):
                level += text[end] == "<"
                level -= text[end] == ">"
                if text[end] == "(" and level == 0:
                    break
            generics = text[start:end].strip()
            bounds = {}
            if generics.startswith("<"):
                for generic in split_outermost(generics[1:-1]):
                    name, _, bound = generic.partition(":")
                    callable = re.search(r"\bFn(?:Once|Mut)?\(", bound)
                    if callable:
                        bounds[name.strip()] = bound[callable.start():].split(" + ")[0].strip().replace("=:", "->")
            close, level = end, 0
            while True:
                level += text[close] in "<([{"
                level -= text[close] in ">)]}"
                if level == 0:
                    break
                close += 1
            def bounded(parameter):
                named = parameter.removeprefix("&").removeprefix("mut ").strip()
                return f"{parameter}: {bounds[named]}" if named in bounds else parameter
            lists = [[bounded(parameter.split(":", 1)[-1].strip().replace("=:", "->"))
                      for parameter in split_outermost(text[end + 1:close])]]
            # The closures returned, as `impl Fn(…) -> …` or a shared or boxed `dyn Fn(…) -> …`.
            returned = re.compile(r"\s*=:\s*(?:impl\s+Fn|(?:(?:::)?(?:std::)?(?:rc::Rc|boxed::Box)|Rc|Box)<dyn\s+Fn)\(")
            while (closure := returned.match(text, close + 1)):
                close, level = closure.end() - 1, 0
                while True:
                    level += text[close] in "<([{"
                    level -= text[close] in ">)]}"
                    if level == 0:
                        break
                    close += 1
                lists.append([parameter.replace("=:", "->")
                              for parameter in split_outermost(text[closure.end():close])])
            parameters["::".join(path + [match.group(2)])] = lists
        elif match.group(0) == "{":
            depth += 1
        else:
            if opened and opened[-1] == depth:
                opened.pop()
                path.pop()
            depth -= 1
    return parameters


# Each client defines these printers, which write a native value in Graded
# notation; the expressions below compose them by type.
OCAML_PRINTERS = """let show_natural n = Z.to_string (Graded_rational.integer_of_natural n)
let show_bool b = if b then "True" else "False"
let show_character code = "(char_of " ^ show_natural code ^ ")"
let show_list show items = "[" ^ String.concat "; " (List.map show items) ^ "]"
let show_maybe show = function None -> "Nothing" | Some item -> "(Just " ^ show item ^ ")"
let show_product show_first show_second (first, second) = "(" ^ show_first first ^ ", " ^ show_second second ^ ")"
"""

RUST_PRINTERS = """fn show_natural(number: &Natural) -> String {
    number.to_string()
}

fn show_bool(value: &bool) -> String {
    if *value { "True" } else { "False" }.to_string()
}

fn show_character(code: &Natural) -> String {
    format!("(char_of {code})")
}

fn show_list<T>(items: &VecDeque<T>, show: &dyn Fn(&T) -> String) -> String {
    format!("[{}]", items.iter().map(show).collect::<Vec<_>>().join("; "))
}

fn show_maybe<T>(item: &Option<T>, show: &dyn Fn(&T) -> String) -> String {
    item.as_ref().map_or("Nothing".to_string(), |item| format!("(Just {})", show(item)))
}

fn show_product<T, U>(pair: &(T, U), show_first: &dyn Fn(&T) -> String, show_second: &dyn Fn(&U) -> String) -> String {
    format!("({}, {})", show_first(&pair.0), show_second(&pair.1))
}
"""



class Universe:
    """The supported types of one export: the native ones and the closed datatypes it declares."""

    def __init__(self, datatypes=(), instances=None, parameters=None, builders=None, natives=None, thunks=()):
        self.datatypes = {datatype.head: datatype for datatype in datatypes}
        self.index = {head: index for index, head in enumerate(sorted(self.datatypes))}
        # The class instances an argument can be given: each ground class
        # type's one published instance constant. A dictionary argument is
        # passed natively and left to instance resolution in Graded.
        self.instances = dict(instances or {})
        # The Rust functions' parameter types, by path.
        self.parameters = dict(parameters or {})
        # The published functions that build values of each other type, such
        # as a codatatype, by the instantiated type, with their argument
        # types; and their native paths in each target.
        self.builders = dict(builders or {})
        self.natives = dict(natives or {})
        # The OCaml paths of the computed constants, which take the unit.
        self.thunks = frozenset(thunks)

    def with_instances(self, instances):
        return Universe(self.datatypes.values(), instances, self.parameters, self.builders, self.natives, self.thunks)

    def with_builders(self, bindings, natives, classes=()):
        """This universe with, as builders, the published functions among `bindings` (constant to
        type text) whose result is of a type it cannot otherwise generate, other than one of the
        `classes`, whose dictionaries are left to instance resolution; whose arguments it can
        generate or are of that type; and whose arguments fix the result's type, which a Rust
        call of it then need not name. `natives` gives each target's native paths."""
        builders = {}
        for constant, text in sorted(bindings.items()):
            generic = signature(parse_type(text))
            if not generic[1].variables <= set().union(*(argument.variables for argument in generic[0])):
                continue
            arguments, result = signature(instantiate(parse_type(text)))
            if result.head in classes or not (self.unsupported(result) or "").startswith("type "):
                continue
            if all(argument == result or not (self.callback(argument) if argument.head == FUNCTION
                                              else self.unsupported(argument)) for argument in arguments):
                builders.setdefault(str(result), []).append((constant, arguments))
        # A type is built only when some builder takes no value of it.
        builders = {type_: functions for type_, functions in builders.items()
                    if any(all(str(argument) != type_ for argument in arguments) for _, arguments in functions)}
        used = {constant for functions in builders.values() for constant, _ in functions}
        return Universe(self.datatypes.values(), self.instances, self.parameters, builders,
                        {target: {constant: path for constant, path in paths.items() if constant in used}
                         for target, paths in natives.items()}, self.thunks)

    def built(self, type_):
        """Whether values of `type_` are given by its builders."""
        return str(type_) in self.builders

    def rust_call(self, path, arguments):
        """A Rust call of the function `path` on the argument expressions, borrowing each one
        its parameter takes by reference, sharing each closure its parameter takes as an
        `Rc<dyn Fn(…)>`, applying each closure it returns to as many of the following
        arguments as it takes, and the last one to each argument beyond them."""
        first, *closures = self.parameters.get(path, [[""] * len(arguments)])
        shared = re.compile(r"(?:(?:::)?(?:std::)?rc::)?Rc<dyn\s+Fn")
        given = [f"&({argument})" if parameter.startswith("&")
                 else f"std::rc::Rc::new({argument})" if shared.match(parameter) else argument
                 for argument, parameter in zip(arguments, first)]
        call, rest = f"{path}({', '.join(given)})", arguments[len(first):]
        for closure in closures:
            if rest:
                call, rest = call + f"({', '.join(rest[:len(closure)])})", rest[len(closure):]
        return call + "".join(f"({argument})" for argument in rest)

    def lent(self, path, index):
        """The positions at which the callback that the function `path` takes as its argument
        `index` receives its arguments by reference."""
        parameters = [parameter for parameters in self.parameters.get(path, []) for parameter in parameters]
        if index >= len(parameters):
            return ()
        callable = re.search(r"\bFn(?:Once|Mut)?\(", parameters[index])
        if not callable:
            return ()
        level, close = 1, callable.end()
        while level:
            level += parameters[index][close] in "<([{"
            level -= parameters[index][close] in ">)]}"
            close += 1
        return tuple(position for position, argument
                     in enumerate(split_outermost(parameters[index][callable.end():close - 1]))
                     if argument.startswith("&"))

    def instance(self, type_):
        """Whether an argument of `type_` is given a published instance."""
        return str(type_) in self.instances

    def implicit(self, type_):
        """Whether an argument of `type_` is a dictionary, which Graded leaves to instance
        resolution: a published instance, or a dimension, whose run-time value is its width."""
        return self.instance(type_) or (type_.head == DIMENSION and width(type_) is not None)

    @classmethod
    def of_export(cls, constructors, ocaml_interface, rust_source):
        """The datatypes whose constructors, as (constant, type text) pairs from the report, have
        exactly one matching declaration in each target, and why each other datatype has none."""
        families = {}
        for constant, text in constructors:
            fields, result = signature(parse_type(text))
            if result.head in NATIVE or not all(argument.variable for argument in result.arguments) \
                    or len(set(result.arguments)) != len(result.arguments):
                continue
            # Rename the instance's variables to the declaration's own order.
            renaming = {argument.head: Type(f"τ{index}") for index, argument in enumerate(result.arguments)}
            family = families.setdefault(result.head, (len(result.arguments), {}))[1]
            family[constant] = tuple(substitute(field, renaming) for field in fields)
        (ocaml, thunks), rust = ocaml_declarations(ocaml_interface), with_links(rust_source, rust_variants(rust_source))
        datatypes, missing = [], {}
        for head, (arity, family) in sorted(families.items()):
            constructors = tuple(family.items())
            names = sorted(normalise(constant.rsplit(".", 1)[1]) for constant, _ in constructors)
            theory, name = head.rsplit(".", 1)
            ocaml_matches = [(path, names_, None) for path, _, count, names_, labels in ocaml
                             if labels is None and count == arity and sorted(map(normalise, names_)) == names]
            rust_matches = [(path, type_name, variants, None) for path, type_name, count, variants, labels in rust
                            if labels is None and count == arity
                            and sorted(normalise(variant) for variant, _ in variants) == names]
            # A datatype of one constructor may instead be a record, named
            # after its type, with a field for each of the constructor's.
            if len(constructors) == 1 and not ocaml_matches:
                ocaml_matches = [(path, (), labels) for path, type_name, count, _, labels in ocaml
                                 if labels and count == arity and len(labels) == len(constructors[0][1])
                                 and normalise(type_name) == normalise(name)]
            if len(constructors) == 1 and not rust_matches:
                rust_matches = [(path, type_name, variants, labels) for path, type_name, count, variants, labels in rust
                                if labels and count == arity and len(labels) == len(constructors[0][1])
                                and normalise(type_name) == normalise(name)]
                rust_matches = ([match for match in rust_matches if normalise("".join(match[0])) == normalise(theory)]
                                or rust_matches)
            ocaml_matches = ([match for match in ocaml_matches if ".".join(match[0]).lower() == theory.lower()]
                             or [match for match in ocaml_matches if not match[0]])
            rust_matches = [match for match in rust_matches if normalise(match[1]) == normalise(name)] or rust_matches
            if len(ocaml_matches) != 1 or len(rust_matches) != 1:
                missing[head] = (f"{len(ocaml_matches)} OCaml and {len(rust_matches)} Rust declarations "
                                 "match its constructors")
                continue
            (ocaml_path, ocaml_names, ocaml_labels), (rust_path, rust_name, variants, rust_labels) = \
                ocaml_matches[0], rust_matches[0]
            sources = [normalise(constant.rsplit(".", 1)[1]) for constant, _ in constructors]
            if ocaml_labels is None:
                ocaml_by_name = {normalise(constructor): constructor for constructor in ocaml_names}
                ocaml_names = tuple(ocaml_by_name[source] for source in sources)
            if rust_labels is None:
                rust_by_name = {normalise(variant): (variant, fields) for variant, fields in variants}
                variants = tuple(rust_by_name[source] for source in sources)
            datatypes.append(Datatype(head, tuple(f"τ{index}" for index in range(arity)), constructors, ocaml_path,
                                      ocaml_names, "::".join(rust_path + (rust_name,)), variants,
                                      ocaml_labels, rust_labels))
        # Each datatype has a printer, so every field must be printable: a
        # function, or a type that is neither native nor a datatype kept
        # here, leaves its datatype out, and then those holding that one.
        def unprintable(type_, kept):
            if type_.variable or type_.head in (NATURAL, WORD, BOOLEAN, CHARACTER):
                return None
            if type_.head not in (LIST, MAYBE, PRODUCT) and type_.head not in kept:
                return type_.head
            return next(filter(None, (unprintable(argument, kept) for argument in type_.arguments)), None)

        while True:
            kept = {datatype.head for datatype in datatypes}
            dropped = {datatype.head: field for datatype in datatypes
                       for field in [next(filter(None, (unprintable(field, kept) for _, fields in datatype.constructors
                                                        for field in fields)), None)] if field}
            if not dropped:
                break
            missing.update((head, f"its field type {field} has no printer") for head, field in dropped.items())
            datatypes = [datatype for datatype in datatypes if datatype.head not in dropped]
        return cls(datatypes, parameters=rust_parameters(rust_source), thunks=thunks), missing

    def unsupported(self, type_, enclosing=()):
        """Why values of `type_` cannot be generated and printed, or None."""
        if type_.head == FUNCTION:
            return "function type"
        if type_.head in (NATURAL, BOOLEAN, CHARACTER):
            return None
        if type_.head in (LIST, MAYBE, PRODUCT):
            return next(filter(None, (self.unsupported(argument, enclosing) for argument in type_.arguments)), None)
        if type_.head == WORD and width(type_) is not None:
            return None
        datatype = self.datatypes.get(type_.head)
        if datatype is None:
            return f"type {type_.head}"
        if type_ in enclosing:
            return None
        if any(head == type_.head for head, _ in enclosing):
            return f"nested recursion in {type_.head}"
        if not any(datatype.base(index) for index in range(len(datatype.constructors))):
            return f"no base constructor of {type_.head}"
        return next(filter(None, (self.unsupported(field, enclosing + (type_,))
                                  for fields in datatype.fields(type_) for field in fields)), None)

    def testability(self, type_text):
        """The instantiated argument and result types of a binding, or the reason it is not testable."""
        arguments, result = signature(instantiate(parse_type(type_text)))
        for argument in arguments:
            reason = (None if self.implicit(argument) or self.built(argument)
                      else self.callback(argument) if argument.head == FUNCTION else self.unsupported(argument))
            if reason:
                return f"argument {reason}"
        reason = self.unsupported(result)
        if reason:
            return f"result {reason}"
        return arguments, result

    def callback(self, type_):
        """Why a function argument of `type_` cannot be given one of the functions below, or None."""
        arguments, result = signature(type_)
        if any(argument.head == FUNCTION for argument in arguments + [result]):
            return "higher-order callback"
        reason = next(filter(None, map(self.unsupported, arguments + [result])), None)
        return f"callback {reason}" if reason else None

    @staticmethod
    def functions(type_):
        """The kinds of function given as an argument of the function type `type_`: a constant;
        a parameter of the result type returned; and for a natural or Boolean parameter, its
        successor, its negation or whether it is zero."""
        arguments, result = signature(type_)
        kinds = [("constant", None)]
        for index, argument in enumerate(arguments):
            if argument == result:
                kinds.append(("parameter", index))
            if argument.head == NATURAL and result.head == NATURAL:
                kinds.append(("successor", index))
            if argument.head == BOOLEAN and result.head == BOOLEAN:
                kinds.append(("negation", index))
            if argument.head == NATURAL and result.head == BOOLEAN:
                kinds.append(("zero", index))
        return kinds

    def function(self, value, type_, notation, lent=()):
        """A function argument as a Graded, OCaml or Rust expression; in Rust, one taking the
        arguments at the `lent` positions by reference, which it copies."""
        arguments, result = signature(type_)
        kind, index = value[:2]
        names = [f"x{position}" for position in range(len(arguments))]
        # The native binders, marking those the body does not use.
        binders = [name if kind != "constant" and position == index else f"_{name}"
                   for position, name in enumerate(names)]
        if notation == "graded":
            body = {"constant": lambda: self.graded(value[2], result), "parameter": lambda: names[index],
                    "successor": lambda: f"(Suc {names[index]})",
                    "negation": lambda: f"(Data.Boolean.Basic.negate {names[index]})",
                    "zero": lambda: f"(case {names[index]} of Zero ⇒ True | Suc _ ⇒ False)"}[kind]()
            return "(" + "".join(f"λ{name} : {self.graded_type(argument)}. "
                                 for name, argument in zip(names, arguments)) + body + ")"
        if notation == "ocaml":
            body = {"constant": lambda: self.ocaml(value[2], result), "parameter": lambda: names[index],
                    "successor": lambda: f"(Graded_rational.successor_natural {names[index]})",
                    "negation": lambda: f"(not {names[index]})",
                    "zero": lambda: f"(Graded_rational.equal_natural {names[index]} Graded_rational.zero_natural)"}[kind]()
            return f"(fun {' '.join(binders)} -> {body})"
        body = {"constant": lambda: self.rust(value[2], result), "parameter": lambda: names[index],
                "successor": lambda: f"graded_rational::successor_natural({names[index]})",
                "negation": lambda: f"!{names[index]}",
                "zero": lambda: f"graded_rational::equal_natural(&{names[index]}, &graded_rational::zero_natural())"}[kind]()
        parameters = ", ".join(f"{binder}: {'&' if position in lent else ''}{self.rust_type(argument)}"
                               for position, (binder, argument) in enumerate(zip(binders, arguments)))
        copies = f"let {names[index]} = {names[index]}.clone(); " if kind != "constant" and index in lent else ""
        return f"move |{parameters}| -> {self.rust_type(result)} {{ {copies}{body} }}"

    def ocaml_call(self, path, arguments):
        """The OCaml application of the function at `path` to the written `arguments`; a computed
        constant, applied to none, is applied to the unit."""
        if not arguments and path in self.thunks:
            arguments = ["()"]
        return f"({' '.join([path] + arguments)})" if arguments else path

    def application(self, value, type_, notation):
        """A built value as its builder's application, in Graded notation or in a target's."""
        constant, values = value
        arguments = dict(self.builders[str(type_)])[constant]
        if notation == "graded":
            written = [self.graded(field, argument) for field, argument in zip(values, arguments)]
            return f"({' '.join([constant] + written)})" if written else constant
        if notation == "ml":
            return self.ocaml_call(self.natives["ml"][constant],
                                   [self.ocaml(field, argument) for field, argument in zip(values, arguments)])
        path = self.natives["rs"][constant]
        return self.rust_call(path, [self.rust(field, argument, self.lent(path, index))
                                     for index, (field, argument) in enumerate(zip(values, arguments))])

    def generate(self, type_, generator, depth=0):
        """A pseudo-random value of `type_`, small enough to compute by hand; for a dictionary,
        the instance constant."""
        if self.instance(type_):
            return self.instances[str(type_)]
        if type_.head == FUNCTION:
            kind, index = generator.choice(self.functions(type_))
            return (kind, index) + ((self.generate(signature(type_)[1], generator, depth + 1),)
                                    if kind == "constant" else ())
        if self.built(type_):
            # Within a built value, only a builder taking no value of the type,
            # since a value of an infinite type is costly to compute with.
            constant, arguments = generator.choice([
                (constant, arguments) for constant, arguments in self.builders[str(type_)]
                if depth == 0 or all(argument != type_ for argument in arguments)])
            return constant, tuple(self.generate(argument, generator, depth + 1) for argument in arguments)
        if type_.head == DIMENSION:
            return width(type_)
        if type_.head == WORD:
            # The extremes often, otherwise any value of the width.
            return generator.choice((0, 1, 2 ** width(type_) - 1, generator.randrange(2 ** width(type_))))
        if type_.head == NATURAL:
            return generator.choice((0, 1, 2, 3)) if generator.random() < 0.5 else generator.randrange(10)
        if type_.head == BOOLEAN:
            return generator.random() < 0.5
        if type_.head == CHARACTER:
            return ord(generator.choice(CHARACTERS))
        if type_.head == LIST:
            return [self.generate(type_.arguments[0], generator, depth + 1)
                    for _ in range(generator.randrange(6 if depth == 0 else 4))]
        if type_.head == MAYBE:
            return None if generator.random() < 0.3 else (self.generate(type_.arguments[0], generator, depth + 1),)
        if type_.head == PRODUCT:
            return tuple(self.generate(argument, generator, depth + 1) for argument in type_.arguments)
        datatype = self.datatypes.get(type_.head)
        if datatype is None:
            raise ValueError(f"cannot generate a value of {type_}")
        # At the depth bound, only a base constructor, whose fields that
        # mention the datatype are empty there.
        index = generator.choice([index for index in range(len(datatype.constructors))
                                  if depth < DEPTH or datatype.base(index)])
        return index, tuple(self.generate(field, generator, depth + 1) if depth < DEPTH
                            else self.bottom(field, datatype.head, generator, depth + 1)
                            for field in datatype.fields(type_)[index])

    def bottom(self, type_, head, generator, depth):
        """A value of a field type in which the datatype `head` occurs only
        within lists and optional values, as `Datatype.nested` reads it:
        each such list or optional value is empty, and the rest is
        generated."""
        if not mentions(type_, head):
            return self.generate(type_, generator, depth)
        if type_.head == LIST:
            return []
        if type_.head == MAYBE:
            return None
        if type_.head == PRODUCT:
            return tuple(self.bottom(argument, head, generator, depth) for argument in type_.arguments)
        raise ValueError(f"{type_} holds a {head} outside a list or an optional value")

    def cases(self, constant, arguments, count):
        """`count` deterministic argument lists for `constant`, one when it takes none."""
        generator = random.Random(constant)
        return [[self.generate(argument, generator) for argument in arguments]
                for _ in range(count if arguments else 1)]

    def graded_type(self, type_):
        """The type in Graded notation, parenthesised when it is an application."""
        if type_.head == FUNCTION:
            return f"({self.graded_type(type_.arguments[0])} → {self.graded_type(type_.arguments[1])})"
        if type_.head == NATURAL:
            return "ℕ"
        if type_.head == BOOLEAN:
            return "bool"
        if type_.head == CHARACTER:
            return "char"
        if type_.head == WORD:
            # A width that is not a numeral is a type constant, such as the
            # unit type of a one-bit word.
            return f"({WORD} {type_.arguments[0].head})"
        if type_.head == PRODUCT:
            return f"({self.graded_type(type_.arguments[0])} × {self.graded_type(type_.arguments[1])})"
        name = {LIST: "list", MAYBE: "maybe"}.get(type_.head, type_.head)
        if type_.head not in (LIST, MAYBE) and type_.head not in self.datatypes and not self.built(type_):
            raise ValueError(f"no Graded notation for {type_}")
        return f"({' '.join([name] + [self.graded_type(argument) for argument in type_.arguments])})" \
            if type_.arguments else name

    def graded(self, value, type_):
        """The value in Graded notation."""
        if type_.head == FUNCTION:
            return self.function(value, type_, "graded")
        if self.built(type_):
            return self.application(value, type_, "graded")
        if type_.head in (NATURAL, WORD):
            return str(value)
        if type_.head == BOOLEAN:
            return "True" if value else "False"
        if type_.head == CHARACTER:
            return f"(char_of {value})"
        if type_.head == LIST:
            return "[" + "; ".join(self.graded(item, type_.arguments[0]) for item in value) + "]"
        if type_.head == MAYBE:
            return "Nothing" if value is None else f"(Just {self.graded(value[0], type_.arguments[0])})"
        if type_.head == PRODUCT:
            return f"({self.graded(value[0], type_.arguments[0])}, {self.graded(value[1], type_.arguments[1])})"
        datatype = self.datatypes.get(type_.head)
        if datatype is None:
            raise ValueError(f"no Graded notation for {type_}")
        index, fields = value
        written = [self.graded(field, field_type) for field, field_type in zip(fields, datatype.fields(type_)[index])]
        constructor = datatype.constructors[index][0]
        return f"({' '.join([constructor] + written)})" if written else constructor

    def ocaml(self, value, type_):
        """The value as an OCaml expression of its native representation."""
        if type_.head == FUNCTION:
            return self.function(value, type_, "ocaml")
        if self.built(type_):
            return self.application(value, type_, "ml")
        if type_.head in (NATURAL, CHARACTER, WORD, DIMENSION):
            return f"(Graded_rational.natural_of_small {value})"
        if type_.head == BOOLEAN:
            return "true" if value else "false"
        if type_.head == LIST:
            return "[" + "; ".join(self.ocaml(item, type_.arguments[0]) for item in value) + "]"
        if type_.head == MAYBE:
            return "None" if value is None else f"(Some {self.ocaml(value[0], type_.arguments[0])})"
        if type_.head == PRODUCT:
            return f"({self.ocaml(value[0], type_.arguments[0])}, {self.ocaml(value[1], type_.arguments[1])})"
        datatype = self.datatypes.get(type_.head)
        if datatype is None:
            raise ValueError(f"no OCaml value for {type_}")
        index, fields = value
        written = [self.ocaml(field, field_type) for field, field_type in zip(fields, datatype.fields(type_)[index])]
        if datatype.ocaml_labels:
            return "{ " + "; ".join(f"{self.ocaml_label(datatype, position)} = {field}"
                                    for position, field in enumerate(written)) + " }"
        constructor = ".".join(("Graded",) + datatype.ocaml_path + (datatype.ocaml_constructors[index],))
        return f"({constructor} ({', '.join(written)}))" if written else constructor

    @staticmethod
    def ocaml_label(datatype, position):
        """A record's label in OCaml, the first qualified by its module so that it names the type."""
        label = datatype.ocaml_labels[position]
        return ".".join(("Graded",) + datatype.ocaml_path + (label,)) if position == 0 else label

    def rust_type(self, type_, generic=False):
        """The native Rust type of the values of `type_`; with `generic`, a declaration's
        variable τi is the type parameter Ti."""
        if generic and type_.variable:
            return "T" + type_.head[1:]
        if type_.head in (NATURAL, CHARACTER, WORD):
            return "Natural"
        if type_.head == BOOLEAN:
            return "bool"
        arguments = [self.rust_type(argument, generic) for argument in type_.arguments]
        if type_.head == LIST:
            return f"VecDeque<{arguments[0]}>"
        if type_.head == MAYBE:
            return f"Option<{arguments[0]}>"
        if type_.head == PRODUCT:
            return f"({arguments[0]}, {arguments[1]})"
        datatype = self.datatypes.get(type_.head)
        if datatype is None:
            raise ValueError(f"no Rust type for {type_}")
        return datatype.rust_path + (f"<{', '.join(arguments)}>" if arguments else "")

    def rust(self, value, type_, lent=()):
        """The value as a Rust expression of its native representation; a function taking the
        arguments at the `lent` positions by reference."""
        if type_.head == FUNCTION:
            return self.function(value, type_, "rust", lent)
        if self.built(type_):
            return self.application(value, type_, "rs")
        if type_.head in (NATURAL, CHARACTER, WORD, DIMENSION):
            return f"natural_of_small({value})"
        if type_.head == BOOLEAN:
            return "true" if value else "false"
        if type_.head == LIST:
            return (f"VecDeque::<{self.rust_type(type_.arguments[0])}>::from(["
                    + ", ".join(self.rust(item, type_.arguments[0]) for item in value) + "])")
        if type_.head == MAYBE:
            return (f"None::<{self.rust_type(type_.arguments[0])}>" if value is None
                    else f"Some({self.rust(value[0], type_.arguments[0])})")
        if type_.head == PRODUCT:
            return f"({self.rust(value[0], type_.arguments[0])}, {self.rust(value[1], type_.arguments[1])})"
        datatype = self.datatypes.get(type_.head)
        if datatype is None:
            raise ValueError(f"no Rust value for {type_}")
        index, fields = value
        variant, native_fields = datatype.rust_variants[index]
        if variant == datatype.rust_path.rsplit("::", 1)[-1] and not native_fields and not type_.arguments:
            return datatype.rust_path  # a unit struct
        # The enum's arguments are written, since its fields need not fix them.
        path = (f"{datatype.rust_path}::<{', '.join(self.rust_type(argument) for argument in type_.arguments)}>"
                if type_.arguments else datatype.rust_path)
        written = [f"{native.module}::Link::new({self.rust(field, field_type)})" if isinstance(native, LinkField)
                   else self.rust(field, field_type)
                   for field, field_type, native in zip(fields, datatype.fields(type_)[index], native_fields)]
        if datatype.rust_labels:
            return f"{path} {{ " + ", ".join(f"{label}: {field}" for label, field in zip(datatype.rust_labels, written)) + " }"
        return f"{path}::{variant}({', '.join(written)})" if written else f"{path}::{variant}"

    def printer(self, head):
        return ({LIST: "show_list", MAYBE: "show_maybe", PRODUCT: "show_product"}.get(head)
                or f"show_datatype_{self.index[head]}")

    def ocaml_show(self, type_, generic=False):
        """An OCaml function writing a native value of `type_` in Graded notation; with
        `generic`, a declaration's variable τi is written by the parameter si."""
        if generic and type_.variable:
            return "s" + type_.head[1:]
        if type_.head in (NATURAL, WORD):
            return "show_natural"
        if type_.head == BOOLEAN:
            return "show_bool"
        if type_.head == CHARACTER:
            return "show_character"
        if type_.head not in (LIST, MAYBE, PRODUCT) and type_.head not in self.datatypes:
            raise ValueError(f"no OCaml printer for {type_}")
        shows = [self.ocaml_show(argument, generic) for argument in type_.arguments]
        return f"({' '.join([self.printer(type_.head)] + shows)})" if shows else self.printer(type_.head)

    def rust_show(self, type_, generic=False):
        """A Rust reference to a function writing a borrowed native value of `type_` in Graded
        notation; with `generic`, a declaration's variable τi is written by the parameter si."""
        if generic and type_.variable:
            return "s" + type_.head[1:]
        if type_.head in (NATURAL, WORD):
            return "&show_natural"
        if type_.head == BOOLEAN:
            return "&show_bool"
        if type_.head == CHARACTER:
            return "&show_character"
        if type_.head not in (LIST, MAYBE, PRODUCT) and type_.head not in self.datatypes:
            raise ValueError(f"no Rust printer for {type_}")
        shows = "".join(f", {self.rust_show(argument, generic)}" for argument in type_.arguments)
        return f"&|value: &{self.rust_type(type_, generic)}| {self.printer(type_.head)}(value{shows})"

    def printer_groups(self):
        """The datatypes in dependency order, mutually recursive ones grouped together:
        an OCaml definition sees only earlier ones and those of its own `let rec`."""
        def mentioned(type_):
            return ({type_.head} & set(self.datatypes)).union(*(mentioned(argument) for argument in type_.arguments))

        uses = {head: set().union(*(mentioned(field) for _, fields in self.datatypes[head].constructors for field in fields))
                for head in self.datatypes}
        groups, order, reach, stack = [], {}, {}, []

        def visit(head):
            order[head] = reach[head] = len(order)
            stack.append(head)
            for used in sorted(uses[head]):
                if used not in order:
                    visit(used)
                    reach[head] = min(reach[head], reach[used])
                elif used in stack:
                    reach[head] = min(reach[head], order[used])
            if reach[head] == order[head]:
                group = stack[stack.index(head):]
                del stack[stack.index(head):]
                groups.append(sorted(group))

        for head in sorted(self.datatypes):
            if head not in order:
                visit(head)
        return groups

    def ocaml_printers(self):
        """The printers an OCaml client defines, each datatype's included."""
        definitions = [OCAML_PRINTERS]
        for group in self.printer_groups():
            for position, head in enumerate(group):
                datatype = self.datatypes[head]
                parameters = "".join(f" s{index}" for index in range(len(datatype.parameters)))
                branches = []
                for index, (constructor, fields) in enumerate(datatype.constructors):
                    names = [f"x{field}" for field in range(len(fields))]
                    written = "".join(f' ^ " " ^ {self.ocaml_show(field, True)} {name}' for field, name in zip(fields, names))
                    if datatype.ocaml_labels:
                        pattern = "{ " + "; ".join(f"{self.ocaml_label(datatype, position)} = {name}"
                                                   for position, name in enumerate(names)) + " }"
                        branches.append(f'  | {pattern} -> "({constructor}"{written} ^ ")"')
                        continue
                    pattern = ".".join(("Graded",) + datatype.ocaml_path + (datatype.ocaml_constructors[index],))
                    branches.append(f'  | {pattern} ({", ".join(names)}) -> "({constructor}"{written} ^ ")"' if fields
                                    else f'  | {pattern} -> "{constructor}"')
                keyword = "and" if position else "let rec"
                definitions.append(f"{keyword} {self.printer(head)}{parameters} = function\n" + "\n".join(branches) + "\n")
        return "".join(definitions)

    def rust_printers(self):
        """The printers a Rust client defines, each datatype's included."""
        definitions = [RUST_PRINTERS]
        for head in sorted(self.datatypes):
            datatype = self.datatypes[head]
            generic = Type(head, tuple(Type(parameter) for parameter in datatype.parameters))
            parameters = "".join(f", s{index}: &dyn Fn(&T{index}) -> String" for index in range(len(datatype.parameters)))
            bounds = f"<{', '.join(f'T{index}' for index in range(len(datatype.parameters)))}>" \
                if datatype.parameters else ""
            branches = []
            for index, (constructor, fields) in enumerate(datatype.constructors):
                variant, native_fields = datatype.rust_variants[index]
                names = [f"x{field}" for field in range(len(fields))]
                arguments = ", ".join(f"({self.rust_show(field, True)})({'&**' if isinstance(native, LinkField) else ''}{name})"
                                      for field, name, native in zip(fields, names, native_fields))
                if datatype.rust_labels:
                    pattern = (f"{datatype.rust_path} {{ "
                               + ", ".join(f"{label}: {name}" for label, name in zip(datatype.rust_labels, names)) + " }")
                elif variant == datatype.rust_path.rsplit("::", 1)[-1] and not native_fields and not datatype.parameters:
                    pattern = datatype.rust_path
                else:
                    pattern = f"{datatype.rust_path}::{variant}" + (f"({', '.join(names)})" if fields else "")
                text = f"({constructor}{' {}' * len(fields)})" if fields else constructor
                branches.append(f'        {pattern} => format!("{text}"{", " + arguments if fields else ""}),')
            definitions.append(f"\n#[allow(dead_code)]\nfn {self.printer(head)}{bounds}(value: &{self.rust_type(generic, True)}"
                               f"{parameters}) -> String {{\n    match value {{\n" + "\n".join(branches) + "\n    }\n}\n")
        return "".join(definitions)
