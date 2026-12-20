/* Instruction names: the decoders and executions of Arm's encodings and
   instruction classes are named after the shortest end of the class's
   name that no other class's name ends with, and after the encoding's
   mnemonic and its other words, with the abbreviations of arm/words.tsv
   expanded; decoders named alike are told apart by their classes. */

val execute_aarch64_instrs_integer_ins_ext_insert_movewide : bits(16) -> bits(16)

function execute_aarch64_instrs_integer_ins_ext_insert_movewide imm = imm

val decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide : bits(16) -> bits(16)

function decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide imm16 =
    execute_aarch64_instrs_integer_ins_ext_insert_movewide(imm16)

val execute_aarch64_instrs_integer_arithmetic_add_sub_immediate : bits(12) -> bits(12)

function execute_aarch64_instrs_integer_arithmetic_add_sub_immediate imm = imm

val decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate : bits(12) -> bits(12)

function decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate imm12 =
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate(imm12)

val execute_aarch64_instrs_integer_logical_immediate : bits(12) -> bits(12)

function execute_aarch64_instrs_integer_logical_immediate imm = imm

val decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx : bits(9) -> bits(9)

function decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx imm9 = imm9

val decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned : bits(12) -> bits(12)

function decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned imm12 = imm12

enum MoveWideOp = {MoveWideOp_N, MoveWideOp_Z, MoveWideOp_K}

val Inverted : MoveWideOp -> bool

function Inverted opcode = opcode == MoveWideOp_N
