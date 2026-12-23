[@@@warning "+4"]

exception Refused = Kernel.Refused

let refuse reason = raise (Refused reason)
