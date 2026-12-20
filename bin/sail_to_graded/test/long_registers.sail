/* The lenses of registers with long names and the machine's alias stay within
   100 columns: the equation continues on the lines after its head. */

register Spe_sample_previous_branch_address_valid_flag : bool
register Implements_mte_canonical_tags_and_stores_only : bool

val Touch : unit -> unit

function Touch () = {
    Spe_sample_previous_branch_address_valid_flag = Implements_mte_canonical_tags_and_stores_only
}
