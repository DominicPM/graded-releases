type valid_format('n : Int) -> Bool = 'n in {32, 64}
type page_number('n : Int), valid_format('n) = bits(if 'n == 32 then 22 else 44)
type page_level('n : Int), valid_format('n) = range(0, if 'n == 32 then 1 else 4)

struct SavedLevel = { depth : page_level(64) }

struct PageEntry('n : Int), valid_format('n) = {
    entry : bits('n),
    page : page_number('n),
    level : page_level('n)
}

function Build32(entry : bits(32), page : bits(22)) -> PageEntry(32) =
    struct { entry = entry, page = page, level = 1 }

function Page64(entry : PageEntry(64)) -> bits(44) = entry.page

function SetLevel64(entry : PageEntry(64), level : range(0, 4)) -> PageEntry(64) =
    {entry with level = level}

function Level64(entry : PageEntry(64)) -> nat = entry.level

union PackedEntry = {
    StoredWord : {('n : Int), 'n in {8, 16}. (bits('n), int('n))}
}

function PackByte(entry : bits(8)) -> PackedEntry = StoredWord(entry, 8)

function ExtendPacked(entry : PackedEntry) -> bits(16) = match entry {
    StoredWord(word, width) => sail_zero_extend(word, 16)
}
