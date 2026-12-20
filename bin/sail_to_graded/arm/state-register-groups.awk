# Apply the State-shard subgroup overlay to the ordinary Arm register table.
BEGIN { FS = "\t" }

function append(previous, line) {
    return previous == "" ? line : previous "\n" line
}

function fail(message) {
    print FILENAME ":" FNR ": " message > "/dev/stderr"
    failed = 1
    exit 1
}

FNR == NR {
    if ($0 == "" || /^#/) next
    if ($1 == "subgroup" && NF == 4) {
        if ($3 in parent) fail("repeated subgroup " $3)
        parent[$3] = $2
        declarations[$2] = append(declarations[$2], $0)
        count++
    } else if ($1 == "registers" && NF == 3) {
        if (!($3 in parent)) fail("register rule for undeclared subgroup " $3)
        group = parent[$3]
        rules[group] = append(rules[group], $0)
    } else if (($1 == "theory" || $1 == "record_theory") && NF == 3) {
        placement = append(placement, $0)
    } else {
        fail("expected a subgroup declaration, theory path or register rule")
    }
    next
}

$1 == "group" && $2 in declarations {
    print
    print declarations[$2]
    declared[$2] = 1
    next
}

$1 == "registers" && $3 in declarations {
    if (!($3 in rules)) fail("no replacement register rules for " $3)
    if (!replaced[$3]++) print rules[$3]
    next
}

{ print }

END {
    if (failed) exit 1
    if (!count) fail("empty subgroup overlay")
    for (group in declarations)
        if (!declared[group] || !replaced[group]) fail("unmatched parent group " group)
    if (placement != "") print placement
}
