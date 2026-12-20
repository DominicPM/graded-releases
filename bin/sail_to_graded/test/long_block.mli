(** Writes the fragment [long_block.sail] to standard output: four
    registers of a bitfield type and a function [Reset] whose body is one
    straight-line block of 2000 writes of their fields and slices, as the
    model's [AArch64_AutoGen_ArchitectureReset] is a block of about 1900
    such writes. The translator's work on such a block must grow linearly
    with its length; [run_fragment --allocation-budget] holds its
    translation to a fixed allocation. *)
