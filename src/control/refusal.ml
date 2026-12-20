exception Refused of string

let refuse reason = raise (Refused reason)
