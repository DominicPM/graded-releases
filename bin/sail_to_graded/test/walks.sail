/* Translation-table walks: an outer repeat loop that fetches a descriptor
   at each level until it reaches a leaf, and an inner one that retries an
   update of the descriptor until the stored value is the one written, as
   AArch64_S1Walk and AArch64_S2Walk do. Their termination measures are
   constants, Sail's repeat 100, which bound the iterations of each loop;
   the walk carries its level, descriptor and descriptor type, and its
   bodies read and write a register. */

enum DescriptorType = {DescriptorType_Table, DescriptorType_Leaf, DescriptorType_Invalid}

register TranslationTable : bits(64)

val DecodeDescriptorType : (bits(64), int) -> DescriptorType

function DecodeDescriptorType (descriptor, level) =
    if [descriptor[0]] == 0b0 then DescriptorType_Invalid
    else if level == 3 | [descriptor[1]] == 0b0 then DescriptorType_Leaf
    else DescriptorType_Table

val FetchDescriptor : int -> bits(64)

function FetchDescriptor level = TranslationTable

termination_measure Walk repeat 100, repeat 100

val Walk : int -> (int, bits(64))

function Walk startlevel = {
    level : int = startlevel;
    descriptor : bits(64) = undefined;
    desctype : DescriptorType = undefined;
    repeat {
        descriptor = FetchDescriptor(level);
        new_descriptor : bits(64) = undefined;
        repeat {
            new_descriptor = descriptor;
            desctype = DecodeDescriptorType(descriptor, level);
            match desctype {
              DescriptorType_Table => {
                  level = level + 1;
                  new_descriptor[10] = Bit(0b1)
              },
              _ => ()
            };
            if new_descriptor != descriptor then {
                TranslationTable = new_descriptor;
                descriptor = TranslationTable
            };
            ()
        } until new_descriptor == descriptor
    } until desctype == DescriptorType_Leaf | desctype == DescriptorType_Invalid;
    (level, descriptor)
}
