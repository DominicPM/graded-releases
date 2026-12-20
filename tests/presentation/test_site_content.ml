(** Publication reads a page's links as a browser would. *)
open Graded_presentation
open Check

let show = String.concat " | "
let values name html = Site_content.attribute_values name html

let () =
  run "attributes are read from real tags" (fun () ->
      check_eq "every value, in page order" ~show ["a.html"; "b.html#x"]
        (values "href" {|<a class="ref" href="a.html">one</a><link rel="x" href="b.html#x">|});
      check_eq "a name only matches whole" ~show ["kept"]
        (values "href" {|<a data-href="no" xlink:href="no" href="kept">|});
      check_eq "single quotes, unquoted values, spaces and case" ~show ["one"; "two"; "three"; "four"]
        (values "id" "<p id='one'><p id=two><p id = \"three\"><P ID=\"four\">");
      check_eq "the value stays as written" ~show ["a&amp;b"] (values "href" {|<a href="a&amp;b">|});
      check_eq "the page's base is no link" ~show ["a.html"]
        (values "href" {|<base href="../"><a href="a.html">|}));
  run "text cannot pose as an attribute" (fun () ->
      check_eq "escaped markup in a code span" ~show []
        (values "href" {|<code>&lt;a href="missing.html"&gt;</code>|});
      check_eq "an unescaped quote in text" ~show ["real"]
        (values "id" {|<p>an id="fake" in prose</p><p id="real">|});
      check_eq "a comment" ~show ["after"]
        (values "href" {|<!-- <a href="hidden"> --><a href="after">|});
      check_eq "a CDATA section" ~show ["after"]
        (values "href" {|<![CDATA[ <a href="hidden"> > ]]><a href="after">|});
      check_eq "a less-than sign that opens nothing" ~show ["after"]
        (values "href" {|1 < 2 <a href="after">|}));
  run "a quoted value holds whatever it likes" (fun () ->
      check_eq "markup inside an attribute opens no tag" ~show ["<a href=\"inner\">"]
        (values "title" "<a title='<a href=\"inner\">'>");
      check_eq "nor is it an attribute of its own" ~show []
        (values "href" "<a title='<a href=\"inner\">'>");
      check_eq "a greater-than sign does not end the tag" ~show ["after"]
        (values "href" {|<a title=">" href="after">|}));
  run "raw elements hide their content" (fun () ->
      check_eq "a script" ~show ["after"]
        (values "href" {|<script>var a = '<a href="hidden">';</script><a href="after">|});
      check_eq "a style, whatever the case of its end tag" ~show ["after"]
        (values "href" {|<style>a::after{content:'<a href="hidden">'}</STYLE ><a href="after">|});
      check_eq "a longer element name does not end a script" ~show ["after"]
        (values "href" {|<script>'</scripted><a href="hidden">'</script><a href="after">|});
      check_eq "a script's own attributes count" ~show ["assets/site.js"]
        (values "src" {|<script src="assets/site.js"></script>|});
      check_eq "a self-closed style in a drawing has no content" ~show ["after"]
        (values "href" {|<svg><style/><a href="after"/></svg>|});
      check_eq "an unclosed script runs to the end" ~show []
        (values "href" {|<script><a href="hidden">|}));
  run "a page that ends inside a tag" (fun () ->
      check_eq "contributes nothing from that tag" ~show ["a"]
        (values "href" {|<a href="a"><a href="b"|});
      check_eq "nor from an unterminated value" ~show ["a"]
        (values "href" {|<a href="a"><a href="b|});
      check_eq "nor from an open comment" ~show ["a"]
        (values "href" {|<a href="a"><!-- <a href="b">|}));
  run "text is escaped straight into a page" (fun () ->
      let added text position length =
        let buffer = Html.buffer 16 in
        Html.add buffer (Html.markup "[");
        Html.add_text buffer text position length;
        Html.to_string (Html.contents buffer) in
      check_eq "a piece of text, escaped" ~show:Fun.id "[&lt;b&gt; &amp; c" (added "a <b> & c 'd'" 2 7);
      check_eq "quotes are text" ~show:Fun.id "['d\"" (added "'d\"" 0 3);
      check_eq "an empty piece" ~show:Fun.id "[" (added "abc" 3 0);
      check "text with nothing to escape is itself" (let plain = "plain text" in Html.to_string (Html.text plain) == plain);
      check_eq "text with something to escape" ~show:Fun.id "x &lt; y" (Html.to_string (Html.text "x < y"));
      check_eq "an attribute escapes quotes" ~show:Fun.id "&quot;a&#39;" (Html.to_string (Html.attribute "\"a'"));
      List.iter (fun (position, length) ->
          invalid_with (Printf.sprintf "bytes %d+%d are outside" position length) "Html.add_text"
            (fun () -> added "abc" position length))
        [(-1, 1); (0, 4); (3, 1); (1, -1)]);
  run "what joins a page as text or an attribute cannot become markup" (fun () ->
      let hostile = "<script>alert(\"x\")</script> & '\"><img src=x onerror=alert(1)>" in
      let page = Html.(element "a" ~attributes:["href", hostile; "title", hostile] (text hostile)
                       ++ void "img" ~attributes:["alt", hostile]) in
      check_eq "every name is escaped where it is written" ~show:Fun.id
        ("<a href=\"&lt;script&gt;alert(&quot;x&quot;)&lt;/script&gt; &amp; &#39;&quot;&gt;&lt;img src=x onerror=alert(1)&gt;\" \
          title=\"&lt;script&gt;alert(&quot;x&quot;)&lt;/script&gt; &amp; &#39;&quot;&gt;&lt;img src=x onerror=alert(1)&gt;\">\
          &lt;script&gt;alert(\"x\")&lt;/script&gt; &amp; '\"&gt;&lt;img src=x onerror=alert(1)&gt;</a>\
          <img alt=\"&lt;script&gt;alert(&quot;x&quot;)&lt;/script&gt; &amp; &#39;&quot;&gt;&lt;img src=x onerror=alert(1)&gt;\">")
        (Html.to_string page);
      check_eq "the page has exactly the tags written for it" ~show:string_of_int
        3 (List.length (String.split_on_char '<' (Html.to_string page)) - 1);
      List.iter (fun name ->
          invalid_with ("an element named " ^ name ^ " is refused") (Printf.sprintf "Html: invalid element name %S" name)
            (fun () -> Html.element name Html.empty))
        ["script onload=x"; ""; "A"; "a>"; "1a"];
      invalid_with "an attribute name is checked" "Html: invalid attribute name \"onclick=x\""
        (fun () -> Html.void "img" ~attributes:["onclick=x", ""]));
  run "HTML is divided and joined only between its tags" (fun () ->
      let page = Html.(element "p" (text "a < b") ++ markup "\n" ++ element "p" (text "c")) in
      let before, after = Html.cut page 15 in
      check_eq "a cut after a tag keeps both sides whole" ~show:Fun.id "<p>a &lt; b</p>|\n<p>c</p>"
        (Html.to_string before ^ "|" ^ Html.to_string after);
      invalid_with "a cut inside an entity is refused" "Html.cut: not at a tag" (fun () -> Html.cut page 6);
      invalid_with "a cut inside text is refused" "Html.cut: not at a tag" (fun () -> Html.cut page 4);
      let buffer = Html.buffer 16 in
      Html.add buffer page;
      check_eq "an insertion between tags" ~show:Fun.id "<p>a &lt; b</p><hr>\n<p>c</p>"
        (Html.to_string (Html.contents_inserting buffer 15 (Html.markup "<hr>")));
      invalid_with "an insertion inside text is refused" "Html.contents_inserting: not at a tag"
        (fun () -> Html.contents_inserting buffer 5 Html.empty));
  run "a script asset too large for one file is written in parts, in order" (fun () ->
      let item index = Printf.sprintf "\"%d%s\"" index (String.make (Site_content.part_bytes / 3) 'x') in
      let items = List.init 7 item in
      let files = Site_content.script_asset ~path:"assets/cards/A.B.js" ~before:"first(" ~continued:"more(" ~after:");"
          items in
      check_eq "the first part at the asset's path, the rest beneath assets/parts" ~show
        ["assets/cards/A.B.js"; "assets/parts/2/cards/A.B.js"; "assets/parts/3/cards/A.B.js";
         "assets/parts/4/cards/A.B.js"]
        (List.map fst files);
      let bracketed opening contents =
        check ("a part opens as it should: " ^ opening) (String.starts_with ~prefix:(opening ^ "[") contents);
        let close = String.index_from contents (String.length opening) ']' in
        check "a part is within the bound" (close - String.length opening <= Site_content.part_bytes);
        String.sub contents (String.length opening + 1) (close - String.length opening - 1) in
      let first, rest = match files with (_, first) :: rest -> first, rest | [] -> assert false in
      let joined = String.concat "," (bracketed "first(" first :: List.map (fun (_, part) -> bracketed "more(" part) rest) in
      check "every item is written once, in order" (joined = String.concat "," items);
      check "the first part names the others"
        (Option.is_some (Graded.Text.find first
                           {|(window.gradedParts||=new Map()).set("assets/cards/A.B.js",["assets/parts/2/cards/A.B.js","assets/parts/3/cards/A.B.js","assets/parts/4/cards/A.B.js"]);|}));
      check_eq "a small asset is one file, naming no parts" ~show:Fun.id "first([\"a\",\"b\"]);"
        (List.assoc "assets/uses/A.js"
           (Site_content.script_asset ~path:"assets/uses/A.js" ~before:"first(" ~after:");" ["\"a\""; "\"b\""]));
      invalid_with "an asset outside assets is refused" "Site_content.script_asset: cards/A.js"
        (fun () -> Site_content.script_asset ~path:"cards/A.js" ~before:"" ~after:"" []));
  run "source moved as a block keeps its markup" (fun () ->
      let code = Html.(element "span" ~attributes:["class", "k"] (text "lemma") ++ markup "\n    "
                       ++ element "span" (text "x")) in
      check_eq "indentation is added and a column dropped" ~show:Fun.id
        "  <span class=\"k\">lemma</span>\n  <span>x</span>"
        (Html.to_string (Html.reindent ~indentation:2 ~column:2 code)));
  finish ()
