[@@@warning "+4"]

type origin = Kernel.origin = Kernel_condition | Grade_exceeded | Not_applicable | Fault

exception Refused = Kernel.Refused

let refuse_as origin reason = raise (Refused {origin; reason})

let refuse reason = refuse_as Not_applicable reason
