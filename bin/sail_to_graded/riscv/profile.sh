# Finite-width families shared by the checked slices and whole RISC-V models.
guest_walk='pt_walk#mutrec_vvv#zUservvvvF#zG_Stagev'
guest_walk_with_global='pt_walk#mutrec_vvv#zUservvvvv#zG_Stagev'
guest_address='translate_stage#mutrec_vvv#zUser#zG_Stage'
guest_page='translate#mutrec_vvvvvv#zUservv#zG_Stagev'
guest_tlb_hit='translate_TLB_hit#mutrec_vvvvv#zUservvvv#zG_Stagev'
guest_tlb_miss='translate_TLB_miss#mutrec_vvvvvv#zUservv#zG_Stagev'
guest_widths="PPN_of_PTE,${guest_walk},${guest_walk_with_global},${guest_address},${guest_tlb_hit},${guest_tlb_miss},${guest_page},add_to_TLB,tlb_get_ppn"
fetch_widths="${guest_widths},pt_walk,translate_stage,translate,translate_TLB_hit,translate_TLB_miss,fetch_bytes"
memory_widths="${fetch_widths},vmem_read_addr,vmem_read_explicit,vmem_read,vmem_write_addr,vmem_write_explicit,vmem_write"
float_widths=float_classify,float_decompose,float_is_nan,float_is_snan,float_is_qnan,float_is_zero,float_is_subnormal,float_is_normal,float_is_inf,float_is_positive,fp_widen
float_widths="${float_widths},get_scalar_fp,fp_add,fp_sub,fp_min,fp_max,fp_eq,fp_gt,fp_ge,fp_lt,fp_le,fp_mul,fp_div,fp_muladd,fp_nmuladd,fp_mulsub,fp_nmulsub"
