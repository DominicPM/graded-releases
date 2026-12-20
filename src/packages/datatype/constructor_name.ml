[@@@warning "+4"]

let snake_case name =
  let buffer = Buffer.create (String.length name + 4) in
  String.iteri (fun index character ->
      match character with
      | 'A' .. 'Z' ->
          if index > 0 && (match name.[index - 1] with 'a' .. 'z' | '0' .. '9' -> true | _ -> false) then
            Buffer.add_char buffer '_';
          Buffer.add_char buffer (Char.lowercase_ascii character)
      | _ -> Buffer.add_char buffer character) name;
  Buffer.contents buffer

let distinct ~taken names =
  let wanted = Hashtbl.create 16 in
  List.iter (fun name -> Hashtbl.replace wanted name (1 + Option.value ~default:0 (Hashtbl.find_opt wanted name))) names;
  let kept name = not (List.mem name taken) && Hashtbl.find wanted name = 1 in
  let used = Hashtbl.create 16 in
  List.iter (fun name -> Hashtbl.replace used name ()) taken;
  List.iter (fun name -> if kept name then Hashtbl.replace used name ()) names;
  List.map (fun name ->
      if kept name then name
      else
        let rec numbered count =
          let candidate = name ^ string_of_int count in
          if Hashtbl.mem used candidate then numbered (count + 1) else candidate in
        let candidate = numbered 1 in
        Hashtbl.replace used candidate ();
        candidate) names

let prefixed prefix constructors =
  distinct ~taken:[] (List.map (fun constructor -> prefix ^ snake_case constructor) constructors)
