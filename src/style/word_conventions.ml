[@@@warning "+4"]

(** British spelling and full operation words; see the interface. *)

(* The stems that take [-ize], as [normal] in [normalize], whose British
   spelling is [-ise]: a closed list, so that [size] and [prize] are not
   read as suffixed. *)
let ize_stems = [
  "author"; "axiomat"; "canonical"; "capital"; "categor"; "central"; "character"; "critic"; "custom"; "diagonal";
  "discret"; "emphas"; "equal"; "factor"; "final"; "formal"; "general"; "global"; "homogen"; "ideal"; "initial";
  "item"; "lexical"; "linear"; "local"; "material"; "maxim"; "memor"; "minim"; "modern"; "natural"; "neutral";
  "normal"; "optim"; "organ"; "orthogonal"; "parameter"; "parametr"; "personal"; "polar"; "priorit"; "quant";
  "random"; "rational"; "real"; "recogn"; "regular"; "serial"; "special"; "stabil"; "standard"; "summar";
  "symmetr"; "synchron"; "theor"; "token"; "triangular"; "trivial"; "util"; "vector"; "visual";
]

let ize_endings = ["e"; "ed"; "es"; "ing"; "ation"; "ations"; "er"; "ers"; "able"]

(* The stems that take [-yze], as [analyze], whose British spelling is [-yse]. *)
let yze_stems = ["anal"; "catal"; "paral"]

let yze_endings = ["e"; "ed"; "es"; "ing"; "er"; "ers"]

(* Whole words, each with its British spelling. *)
let words =
  let forms stem british endings = List.map (fun ending -> stem ^ ending, british ^ ending) endings in
  forms "color" "colour" [""; "s"; "ed"; "ing"; "ings"; "ful"; "less"]
  @ forms "behavior" "behaviour" [""; "s"; "al"]
  @ forms "neighbor" "neighbour" [""; "s"; "ing"; "hood"; "hoods"]
  @ forms "favor" "favour" [""; "s"; "ed"; "able"; "ite"]
  @ forms "honor" "honour" [""; "s"; "ed"]
  @ forms "labor" "labour" [""; "s"]
  @ forms "fiber" "fibre" [""; "s"]
  @ [ "center", "centre"; "centers", "centres"; "centered", "centred"; "centering", "centring";
      "labeled", "labelled"; "labeling", "labelling"; "modeled", "modelled"; "modeling", "modelling";
      "traveled", "travelled"; "traveling", "travelling"; "gray", "grey"; "defense", "defence";
      "offense", "offence" ]

let suffixed stems endings american british word =
  List.find_map (fun stem ->
      List.find_map (fun ending ->
          if word = stem ^ american ^ ending then Some (stem ^ british ^ ending) else None) endings) stems

let british word =
  let lower = String.lowercase_ascii word in
  let found = match List.assoc_opt lower words with
    | Some british -> Some british
    | None ->
        match suffixed ize_stems ize_endings "iz" "is" lower with
        | Some british -> Some british
        | None -> suffixed yze_stems yze_endings "yz" "ys" lower in
  let capitalised = word <> "" && Char.uppercase_ascii word.[0] = word.[0] && Char.lowercase_ascii word.[0] <> word.[0] in
  let all_capitals = String.uppercase_ascii word = word && String.length word > 1 in
  if all_capitals then None
  else Option.map (fun british -> if capitalised then String.capitalize_ascii british else british) found

let abbreviations = ["mul", "multiply"; "sub", "subtract"; "neg", "negate"; "mem", "member"; "div", "divide"]

let abbreviation word = List.assoc_opt word abbreviations
