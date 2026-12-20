#!/usr/bin/env python3
"""Generate mathematical-symbols.json, the Symbols view's palette and the
abbreviation table, from the table below.

Run it from anywhere after editing the table:

    python3 editors/vscode/mathematical-symbols.py

It needs Python 3.11 or later, for its Unicode character names, and a TeX
installation providing unicode-math-table.tex (found with kpsewhich), whose
command names become further abbreviations: \\BbbR, \\mscrA, \\leqslant and
so on.

The table is a list of categories (`# Category`), each a list of sections
(`## Section`). Inside a section, each line is one of

    symbol<TAB>description<TAB>abbreviations
        one symbol, with a description (empty: from its Unicode name) and the
        names that `\\name` expands to, separated by spaces;
    symbol symbol ...
        symbols listed without anything further;
    alphabet STYLE upper|lower|digits [prefix]
        a complete alphabet of mathematical letters or digits, such as
        `alphabet DOUBLE-STRUCK upper bb`, with the letters that Unicode
        places in Letterlike Symbols, and abbreviations prefix + letter;
    range U+XXXX..U+YYYY
        every assigned character in the range;
    rest U+XXXX..U+YYYY [pattern]
        every assigned character in the range that the table places nowhere
        else, optionally only those whose Unicode name matches the regular
        expression.

A symbol may appear in several sections; it is still one symbol, with at most
one description, and its abbreviations are gathered from every appearance.
"""

import json
import re
import subprocess
import sys
import unicodedata
from pathlib import Path

TABLE = r"""
# Logic
## Connectives
¬	not	neg lnot not
∧	and	land wedge and
∨	or	lor vee or
⊻	exclusive or	veebar xor
⊼	nand	barwedge nand
⊽	nor	nor
⇒	implies	Rightarrow implies
⇐	is implied by	Leftarrow
⇔	if and only if	Leftrightarrow iff
⟹	long implies	Longrightarrow
⟸	long implied by	Longleftarrow
⟺	long if and only if	Longleftrightarrow
→ ←  ↔
⊸	linear implication	multimap
⟜	reverse linear implication
⧟	linear equivalence
⅋	par	parr
⩑ ⩒ ⩓ ⩔ ⩕ ⩖ ⩗ ⩘ ⩙ ⩚ ⩛ ⩜ ⩝ ⩞ ⩟ ⩠ ⩡ ⩢ ⩣
## Quantifiers
∀	for all	forall
∃	there exists	exists
∄	there does not exist	nexists
⋀	big and	bigwedge
⋁	big or	bigvee
## Truth and entailment
⊤	true, top	top
⊥	false, bottom	bot
⊢	proves	vdash
⊬	does not prove	nvdash
⊣	is proved by, left adjoint	dashv
⊨	models	models vDash
⊭	does not model	nvDash
⊩	forces	Vdash
⊮	does not force	nVdash
⊪	triple vertical bar turnstile	Vvdash
⊫	double vertical bar double turnstile	VDash
⊯	negated double vertical bar double turnstile	nVDash
⊦ ⊧ ⫞ ⫟ ⫠ ⟛ ⟝ ⟞ ⫢ ⫣ ⫤ ⫥ ⫦ ⫧ ⫨ ⫩ ⫪ ⫫ ⫬ ⫭
## Modal and proof
□	white square; box, necessarily	Box square
◇	white diamond; diamond, possibly	Diamond lozenge
⊡ ⟐ ⧫
∴	therefore	therefore
∵	because	because
∎	end of proof	qed
⊠ ⊞

# Sets
## Membership
∈	element of	in
∉	not an element of	notin
∋	contains as member	ni
∌	does not contain as member	notni
∊ ∍ ⋲ ⋳ ⋴ ⋵ ⋶ ⋷ ⋸ ⋹ ⋺ ⋻ ⋼ ⋽ ⋾ ⋿ ⟒ ⫙
## Subsets
⊂	subset of	subset
⊆	subset of or equal	subseteq
⊊	proper subset of	subsetneq
⊄	not a subset of	nsubset
⊈	neither subset nor equal	nsubseteq
⊃	superset of	supset
⊇	superset of or equal	supseteq
⊋	proper superset of	supsetneq
⊅	not a superset of	nsupset
⊉	neither superset nor equal	nsupseteq
⋐ ⋑ ⫅ ⫆ ⫋ ⫌ ⪽ ⪾ ⪿ ⫀ ⫁ ⫂ ⫃ ⫄ ⫇ ⫈ ⫉ ⫊ ⫍ ⫎ ⫏ ⫐ ⫑ ⫒ ⫓ ⫔ ⫕ ⫖ ⫗ ⫘ ⟃ ⟄
## Operations
∪	union	cup union
∩	intersection	cap inter
⊎	multiset union	uplus
∖	set difference	setminus
△	symmetric difference	triangle symdiff
ᶜ	complement	complement
∁	complement operator	Complement
⊍ ⊌ ⋒ ⋓ ⧵ ⩀ ⩁ ⩂ ⩃ ⩄ ⩅ ⩆ ⩇ ⩈ ⩉ ⩊ ⩋ ⩌ ⩍ ⩎ ⩏ ⩐
## Big operators
⋃	big union	bigcup
⋂	big intersection	bigcap
⨄	big multiset union	biguplus
⨆	big square union	bigsqcup
⨅	big square intersection	bigsqcap
⨃ ⨉
## Special sets
∅	empty set	emptyset empty
𝒫	power set	powerset calP
℘	Weierstrass p	wp
⦰ ⦱ ⦲ ⦳ ⦴
ℕ ℤ ℚ ℝ ℂ ℙ ℍ 𝔽 𝕋 𝕂 𝔸 𝕊
ℵ ℶ ℷ ℸ

# Order
## Order
≤	less than or equal	le leq
≥	greater than or equal	ge geq
≪	much less than	ll
≫	much greater than	gg
≲	less than or similar	lesssim
≳	greater than or similar	gtrsim
≦ ≧ ⩽ ⩾ ⋘ ⋙ ≶ ≷ ⋚ ⋛ ⪋ ⪌ ⪅ ⪆ ⪕ ⪖ ⪙ ⪚ ⪛ ⪜ ⪝ ⪞ ⪡ ⪢ ⫷ ⫸ ⫹ ⫺
## Precedence
≺	precedes	prec
≼	precedes or equals	preceq
≻	succeeds	succ
≽	succeeds or equals	succeq
≾ ≿ ⋞ ⋟ ⪯ ⪰ ⪱ ⪲ ⪳ ⪴ ⪷ ⪸ ⪻ ⪼ ⊰ ⊱
## Lattices
⊓	square intersection, meet	sqcap
⊔	square union, join	sqcup
⊏	square image of	sqsubset
⊐	square original of	sqsupset
⊑	square image of or equal	sqsubseteq
⊒	square original of or equal	sqsupseteq
⋤ ⋥ ⩎ ⩏ ⋏ ⋎ ⊤ ⊥ ⨅ ⨆
## Negated order
≮	not less than	nless
≯	not greater than	ngtr
≰	neither less nor equal	nleq
≱	neither greater nor equal	ngeq
⊀ ⊁ ⋠ ⋡ ⋢ ⋣ ⋦ ⋧ ⋨ ⋩ ≨ ≩ ≴ ≵ ≸ ≹ ⪇ ⪈ ⪉ ⪊ ⪵ ⪶ ⪹ ⪺

# Relations
## Equality and definition
≠	not equal	neq ne
≡	identical to	equiv
≢	not identical to	nequiv
≜	equal by definition	triangleq
≔	defined as	coloneq
≐	approaches the limit	doteq
≣ ≕ ⩴ ⩵ ⩶ ≝ ≞ ≟ ≑ ≒ ≓ ≖ ≗ ≘ ≙ ≚ ≛ ⩦ ⩧ ⩮ ⩯ ⩰ ⩷
## Equivalence and similarity
∼	similar	sim
≃	asymptotically equal	simeq
≅	congruent, isomorphic	cong iso
≇	not congruent	ncong
≈	almost equal	approx
≍	equivalent to	asymp
∝	proportional to	propto
≬	between	between
≁ ≄ ≆ ≉ ≊ ≋ ≌ ≭ ≎ ≏ ∽ ⋍ ∻ ≂ ∾ ∿ ⩬ ⩭ ⩱ ⩲ ⩳
## Divisibility and geometry
∣	divides	mid divides
∤	does not divide	nmid
∥	parallel to	parallel
∦	not parallel to	nparallel
⟂	perpendicular	perp
⫽ ⫲ ⫳ ⟊
## Normal subgroups
⊲	normal subgroup of	lhd triangleleft
⊳	contains as normal subgroup	rhd triangleright
⊴	normal subgroup of or equal	unlhd trianglelefteq
⊵	contains as normal subgroup or equal	unrhd trianglerighteq
⋪ ⋫ ⋬ ⋭ ⧏ ⧐
## Other relations
⊶ ⊷ ⊹ ∷ ∺ ∹ ⋔ ⫚ ⫛ ⟜

# Algebra
## Arithmetic
×	times, product	times
÷	divided by	div
±	plus or minus	pm
∓	minus or plus	mp
∔	dot plus	dotplus
−	minus sign	minus
⋅	dot	cdot
∙	bullet operator	bullet
∗	asterisk	ast
⋆	star	star
•	bullet	smul
·	middle dot	centerdot
∕ ⁄ ⨢ ⨣ ⨤ ⨥ ⨦ ⨧ ⨨ ⨩ ⨪ ⨫ ⨬ ⨭ ⨮ ⨯ ⨰ ⨱ ⨲ ⨳ ⨴ ⨵ ⨶ ⨷ ⨹ ⨺ ⨻ ⨼ ⨽
## Composition and products
∘	composition	circ
⨾	relational composition	fcmp
⨟	forward composition
⁻¹	inverse	inv
˘	converse	conv
̄	numeral of a natural number, a combining macron	numeral
×ˢ	set product	sprod
⋉	left semidirect product	ltimes
⋊	right semidirect product	rtimes
⋈	join	bowtie
≀	wreath product	wr
†	dagger, adjoint	dagger
‡	double dagger	ddagger
⊺	transpose	intercal
⋋ ⋌ ⨝ ⟕ ⟖ ⟗ ⨿ ⫫
## Circled and squared
⊕	direct sum	oplus
⊖	circled minus	ominus
⊗	tensor product	otimes
⊘	circled division	oslash
⊙	circled dot	odot
⊛	circled asterisk	circledast
⊚	circled ring	circledcirc
⊞	squared plus	boxplus
⊟	squared minus	boxminus
⊠	squared times	boxtimes
⊡	squared dot	boxdot
⊜ ⊝ ⦶ ⦷ ⦸ ⦹ ⦺ ⦻ ⦼ ⦽ ⦾ ⦿ ⧀ ⧁ ⨸ ⧄ ⧅ ⧆ ⧇ ⧈ ⟎ ⟏
## Big operators
∑	sum	sum
∏	product	prod
∐	coproduct	coprod
⨁	big direct sum	bigoplus
⨂	big tensor product	bigotimes
⨀	big circled dot	bigodot
⋀ ⋁ ⋃ ⋂ ⨆ ⨅ ⨊ ⨈ ⨇ ⫿ ⫼ ⅀
## Categories and morphisms
↦ ↪ ↠ ↣ ⟶ ⟹ ⇉ ⇒ ⥤ ⊣ ≅ ∘ ⋆ ⟼ ↝ ⇝ ⤳

# Analysis
## Integrals
∫	integral	int
∬	double integral	iint
∭	triple integral	iiint
∮	contour integral	oint
⨌ ∯ ∰ ∱ ∲ ∳ ⨋ ⨍ ⨎ ⨏ ⨐ ⨑ ⨒ ⨓ ⨔ ⨕ ⨖ ⨗ ⨘ ⨙ ⨚ ⨛ ⨜ ⌠ ⌡ ⎮
## Derivatives and roots
∂	partial derivative	partial
∇	nabla	nabla
∆	increment, Laplacian	increment
∞	infinity	infty
√	square root	sqrt
∛	cube root	cbrt
∜	fourth root	fourthroot
′ ″ ‴ ⁗ ⅆ ⅅ ⅇ ⅈ ⅉ ⧜ ⧝ ⧞
## Limits and asymptotics
→ ⟶ ↗ ↘ ↑ ↓ ∝ ≍ ≃ ≪ ≫ ∼
## Ellipses and colons
…	ellipsis	ldots
⋯	centred ellipsis	cdots
⋮	vertical ellipsis	vdots
⋱	diagonal ellipsis	ddots
⋰	up right diagonal ellipsis	adots
∶ ∷ ∴ ∵ ∸ ∹
## Geometry
∠	angle	angle
∡	measured angle	measuredangle
⊾	right angle	rightangle
°	degree	degree
⌀	diameter	diameter
∢ ⦛ ⦜ ⦝ ⦞ ⦟ ⦠ ⦡ ⦢ ⦣ ⦤ ⦥ ⦦ ⦧ ⦨ ⦩ ⦪ ⦫ ⦬ ⦭ ⦮ ⦯ ⟀ ⌒ ⌓ ⟂ ∥ △ ▱ ⊿

# Arrows
## Arrows
→	function arrow, to	to rightarrow
←	from	gets leftarrow
↔	left right arrow	leftrightarrow
↑	up arrow	uparrow
↓	down arrow	downarrow
↕	up down arrow	updownarrow
↗	north east arrow	nearrow
↘	south east arrow	searrow
↙	south west arrow	swarrow
↖	north west arrow	nwarrow
## Double arrows
⇑	double up arrow	Uparrow
⇓	double down arrow	Downarrow
⇕	double up down arrow	Updownarrow
⇒ ⇐ ⇔ ⇖ ⇗ ⇘ ⇙ ⇚ ⇛ ⤂ ⤃ ⤄ ⤇ ⤆
## Long arrows
⟶	long right arrow	longrightarrow
⟵	long left arrow	longleftarrow
⟷	long left right arrow	longleftrightarrow
⟼	long maps to	longmapsto
⟹ ⟸ ⟺ ⟻ ⟽ ⟾ ⟿
## Maps, hooks and tails
↦	maps to	mapsto
↪	injection	hookrightarrow into
↩	hook left arrow	hookleftarrow
↠	surjection	twoheadrightarrow onto
↣	arrow with tail	rightarrowtail
↝	leads to	leadsto
⇝	squiggly arrow	rightsquigarrow
⥤	functor	functor
↤ ↥ ↧ ↞ ↢ ⤖ ⤚ ⤙ ⤛ ⤜ ↬ ↫ ↜ ⇜ ⤳ ⤏ ⤎ ⤍ ⤌ ⤐ ⇸ ⤔ ⤕ ⤀ ⤁ ⤗ ⤘ ↨
## Harpoons
⇀	harpoon	rightharpoonup
⇁	harpoon down	rightharpoondown
↼	left harpoon	leftharpoonup
⇌	equilibrium	rightleftharpoons
↾	restriction, up harpoon right	upharpoonright restrict
↽ ↿ ⇂ ⇃ ⇋ ⥊ ⥋ ⥌ ⥍ ⥎ ⥏ ⥐ ⥑ ⥒ ⥓ ⥔ ⥕ ⥖ ⥗ ⥘ ⥙ ⥚ ⥛ ⥜ ⥝ ⥞ ⥟ ⥠ ⥡ ⥢ ⥣ ⥤ ⥥ ⥦ ⥧ ⥨ ⥩ ⥪ ⥫ ⥬ ⥭ ⥮ ⥯ ⥼ ⥽ ⥾ ⥿
## Paired arrows
⇉	paired arrows	rightrightarrows
⇇	paired left arrows	leftleftarrows
⇄ ⇅ ⇆ ⇈ ⇊ ⇵ ⇶ ⤝ ⤞ ⤟ ⤠
## Negated arrows
↛	does not map to	nrightarrow
↚	not from	nleftarrow
⇏	does not imply	nRightarrow
⇍	is not implied by	nLeftarrow
⇎	not if and only if	nLeftrightarrow
↮ ⇷ ⇹ ⇺ ⇻ ⇼ ⤉ ⤈ ⬳ ⥇ ⥈
## Circular arrows
↺	anticlockwise	circlearrowleft
↻	clockwise	circlearrowright
⟲ ⟳ ↶ ↷ ⤸ ⤹ ⤺ ⤻ ⤼ ⤽ ⥀ ⥁ ⤾ ⤿ ⟴
## More arrows
rest U+2190..U+21FF
## Supplemental arrows
rest U+27F0..U+27FF
rest U+2900..U+297F

# Brackets
## Pairs
⟨	left angle bracket	langle
⟩	right angle bracket	rangle
⟪	left double angle bracket	llangle
⟫	right double angle bracket	rrangle
⟦	left semantic bracket	llbracket
⟧	right semantic bracket	rrbracket
⦃	left white curly bracket	lBrace
⦄	right white curly bracket	rBrace
⌈	left ceiling	lceil
⌉	right ceiling	rceil
⌊	left floor	lfloor
⌋	right floor	rfloor
⌜	left corner	ulcorner
⌝	right corner	urcorner
«	left guillemet	laquo
»	right guillemet	raquo
‹	single left guillemet	lsaquo
›	single right guillemet	rsaquo
⌞ ⌟ ⟬ ⟭ ⟮ ⟯ ⦅ ⦆ ⦇ ⦈ ⦉ ⦊ ⦋ ⦌ ⦍ ⦎ ⦏ ⦐ ⦑ ⦒ ⦓ ⦔ ⦕ ⦖ ⦗ ⦘ ⁅ ⁆ ⟅ ⟆ ⧘ ⧙ ⧚ ⧛ ⧼ ⧽ ⸢ ⸣ ⸤ ⸥ ⸨ ⸩
## Bars and fences
‖	norm	Vert norm
∣ ∥ ⦀ ⦙ ⦚ ¦ ⫴ ⫼ ⧙
## Extensible pieces
⎛ ⎜ ⎝ ⎞ ⎟ ⎠ ⎡ ⎢ ⎣ ⎤ ⎥ ⎦ ⎧ ⎨ ⎩ ⎪ ⎫ ⎬ ⎭ ⎰ ⎱ ⎲ ⎳ ⎴ ⎵ ⎶ ⏜ ⏝ ⏞ ⏟ ⏠ ⏡ ⎸ ⎹ ⎺ ⎻ ⎼ ⎽ ⌠ ⌡

# More operators
## Mathematical Operators
rest U+2200..U+22FF
## Supplemental Mathematical Operators
rest U+2A00..U+2AFF
## Miscellaneous Mathematical Symbols-A
rest U+27C0..U+27EF
## Miscellaneous Mathematical Symbols-B
rest U+2980..U+29FF
## Miscellaneous Technical
rest U+2300..U+23FF

# Greek
## Lowercase
α	alpha	alpha
β	beta	beta
γ	gamma	gamma
δ	delta	delta
ε	epsilon	epsilon
ζ	zeta	zeta
η	eta	eta
θ	theta	theta
ι	iota	iota
κ	kappa	kappa
λ	lambda	lambda
μ	mu	mu
ν	nu	nu
ξ	xi	xi
ο	omicron	omicron
π	pi	pi
ρ	rho	rho
σ	sigma	sigma
ς	final sigma	varsigma
τ	tau	tau
υ	upsilon	upsilon
φ	phi	phi
χ	chi	chi
ψ	psi	psi
ω	omega	omega
## Uppercase
Α	capital alpha	Alpha
Β	capital beta	Beta
Γ	capital gamma	Gamma
Δ	capital delta	Delta
Ε	capital epsilon	Epsilon
Ζ	capital zeta	Zeta
Η	capital eta	Eta
Θ	capital theta	Theta
Ι	capital iota	Iota
Κ	capital kappa	Kappa
Λ	capital lambda	Lambda
Μ	capital mu	Mu
Ν	capital nu	Nu
Ξ	capital xi	Xi
Ο	capital omicron	Omicron
Π	capital pi	Pi
Ρ	capital rho	Rho
Σ	capital sigma	Sigma
Τ	capital tau	Tau
Υ	capital upsilon	Upsilon
Φ	capital phi	Phi
Χ	capital chi	Chi
Ψ	capital psi	Psi
Ω	capital omega	Omega
## Variant forms
ϵ	lunate epsilon	varepsilon
ϑ	theta symbol	vartheta
ϖ	pi symbol	varpi
ϱ	rho symbol	varrho
ϕ	phi symbol	varphi
ϰ	kappa symbol	varkappa
ϐ	beta symbol	varbeta
ϴ	capital theta symbol	varTheta
ϒ	upsilon with hook symbol	varUpsilon
϶	reversed lunate epsilon	backepsilon
Ϝ	digamma	Digamma
ϝ	small digamma	digamma
Ϙ Ϟ ϟ ϙ Ϛ ϛ Ϡ ϡ Ͱ ͱ Ϸ ϸ
## Bold
range U+1D6A8..U+1D6E1
## Italic
range U+1D6E2..U+1D71B
## Bold italic
range U+1D71C..U+1D755
## Sans-serif bold
range U+1D756..U+1D78F

# Double-struck
## Capitals
alphabet DOUBLE-STRUCK upper bb
## Small letters
alphabet DOUBLE-STRUCK lower bb
## Digits
alphabet DOUBLE-STRUCK digits bb
## Italic and Greek
ⅅ ⅆ ⅇ ⅈ ⅉ ℼ ℽ ℾ ℿ ⅀

# Script
## Capitals
alphabet SCRIPT upper cal
## Small letters
alphabet SCRIPT lower cal
## Bold capitals
alphabet BOLD SCRIPT upper
## Bold small letters
alphabet BOLD SCRIPT lower

# Fraktur
## Capitals
alphabet FRAKTUR upper frak
## Small letters
alphabet FRAKTUR lower frak
## Bold capitals
alphabet BOLD FRAKTUR upper
## Bold small letters
alphabet BOLD FRAKTUR lower

# Bold and italic
## Bold capitals
alphabet BOLD upper bf
## Bold small letters
alphabet BOLD lower bf
## Bold digits
alphabet BOLD digits
## Italic capitals
alphabet ITALIC upper
## Italic small letters
alphabet ITALIC lower
𝚤 𝚥
## Bold italic capitals
alphabet BOLD ITALIC upper
## Bold italic small letters
alphabet BOLD ITALIC lower

# Sans-serif and monospace
## Sans-serif
alphabet SANS-SERIF upper
alphabet SANS-SERIF lower
alphabet SANS-SERIF digits
## Sans-serif bold
alphabet SANS-SERIF BOLD upper
alphabet SANS-SERIF BOLD lower
alphabet SANS-SERIF BOLD digits
## Sans-serif italic
alphabet SANS-SERIF ITALIC upper
alphabet SANS-SERIF ITALIC lower
## Sans-serif bold italic
alphabet SANS-SERIF BOLD ITALIC upper
alphabet SANS-SERIF BOLD ITALIC lower
## Monospace
alphabet MONOSPACE upper
alphabet MONOSPACE lower
alphabet MONOSPACE digits

# Letter-like
## Letter-like symbols
ℵ	aleph	aleph
ℶ	beth	beth
ℷ	gimel	gimel
ℸ	dalet	daleth
ℏ	reduced Planck constant	hbar
ℓ	script l	ell
ℑ	imaginary part	Im
ℜ	real part	Re
ı	dotless i	imath
ȷ	dotless j	jmath
℘ ℎ ℧ ℩ ℮ Ⅎ ⅎ ⅁ ⅂ ⅃ ⅄ ⅋ ℇ ℈ ℔ ℞ ℟ ℣ ℥ ℺ ⅊ ⅌ ⅍ ℁ ℀ ℅ ℆
## Units and marks
℃ ℉ Å K Ω ℧ № ℗ ℠ ™ © ®

# Scripts
## Subscripts
₀	subscript 0	_0
₁	subscript 1	_1
₂	subscript 2	_2
₃	subscript 3	_3
₄	subscript 4	_4
₅	subscript 5	_5
₆	subscript 6	_6
₇	subscript 7	_7
₈	subscript 8	_8
₉	subscript 9	_9
₊	subscript +	_+
₋	subscript -	_-
₌	subscript =	_=
₍	subscript (	_(
₎	subscript )	_)
ₐ	subscript a	_a
ₑ	subscript e	_e
ₕ	subscript h	_h
ᵢ	subscript i	_i
ⱼ	subscript j	_j
ₖ	subscript k	_k
ₗ	subscript l	_l
ₘ	subscript m	_m
ₙ	subscript n	_n
ₒ	subscript o	_o
ₚ	subscript p	_p
ᵣ	subscript r	_r
ₛ	subscript s	_s
ₜ	subscript t	_t
ᵤ	subscript u	_u
ᵥ	subscript v	_v
ₓ	subscript x	_x
ₔ ᵦ ᵧ ᵨ ᵩ ᵪ
## Superscripts
⁰	superscript 0	^0
¹	superscript 1	^1
²	superscript 2	^2
³	superscript 3	^3
⁴	superscript 4	^4
⁵	superscript 5	^5
⁶	superscript 6	^6
⁷	superscript 7	^7
⁸	superscript 8	^8
⁹	superscript 9	^9
⁺	superscript +	^+
⁻	superscript -	^-
⁼	superscript =	^=
⁽	superscript (	^(
⁾	superscript )	^)
ⁱ	superscript i	^i
ⁿ	superscript n	^n
⁻¹
## Superscript letters
ᵃ	superscript a	^a
ᵇ	superscript b	^b
ᶜ		^c
ᵈ	superscript d	^d
ᵉ	superscript e	^e
ᶠ	superscript f	^f
ᵍ	superscript g	^g
ʰ	superscript h	^h
ʲ	superscript j	^j
ᵏ	superscript k	^k
ˡ	superscript l	^l
ᵐ	superscript m	^m
ᵒ	superscript o	^o
ᵖ	superscript p	^p
ʳ	superscript r	^r
ˢ	superscript s	^s
ᵗ	superscript t	^t
ᵘ	superscript u	^u
ᵛ	superscript v	^v
ʷ	superscript w	^w
ˣ	superscript x	^x
ʸ	superscript y	^y
ᶻ	superscript z	^z
ᴬ	superscript A	^A
ᴮ	superscript B	^B
ᴰ	superscript D	^D
ᴱ	superscript E	^E
ᴳ	superscript G	^G
ᴴ	superscript H	^H
ᴵ	superscript I	^I
ᴶ	superscript J	^J
ᴷ	superscript K	^K
ᴸ	superscript L	^L
ᴹ	superscript M	^M
ᴺ	superscript N	^N
ᴼ	superscript O	^O
ᴾ	superscript P	^P
ᴿ	superscript R	^R
ᵀ	superscript T	^T
ᵁ	superscript U	^U
ⱽ	superscript V	^V
ᵂ	superscript W	^W
ᵅ ᵝ ᵞ ᵟ ᵋ ᶿ ᶥ ᶲ ᵠ ᵡ ᵊ
## Primes and accents
′	prime	prime
″	double prime	dprime
‴	triple prime	trprime
⁗	quadruple prime	qprime
̂	hat, a combining circumflex for a dual or transform	hat
̃	tilde, a combining tilde	tilde
‾	overline, the conjugate of a bracketed expression	overline
‵ ‶ ‷ ˘ ˙ ˆ ˇ ˜ ¨ ´ ˝ ¯ ˚ ¸ ˛
## Fractions
½ ⅓ ⅔ ¼ ¾ ⅕ ⅖ ⅗ ⅘ ⅙ ⅚ ⅐ ⅛ ⅜ ⅝ ⅞ ⅑ ⅒ ⅟ ↉ ⁄
## Roman numerals
range U+2160..U+2182

# Shapes and marks
## Squares and rectangles
□
■	black square	blacksquare
rest U+25A0..U+25FF SQUARE|RECTANGLE|PARALLELOGRAM
## Circles
○	white circle	bigcirc
●	black circle	blackcircle
rest U+25A0..U+25FF CIRCLE|BULLSEYE|FISHEYE
## Triangles
▲	black up triangle	blacktriangle
▽	white down triangle	triangledown
◁	white left triangle	lhdwhite
▷	white right triangle	rhdwhite
rest U+25A0..U+25FF TRIANGLE|POINTER
## Diamonds and other shapes
◇
◆	black diamond	blacklozenge
rest U+25A0..U+25FF
## Checks, crosses and stars
✓	check mark	checkmark
✗	cross mark	crossmark
★	black star	bigstar
✔ ✘ ✕ ✖ ☐ ☑ ☒ ☆ ✦ ✧ ✩ ✪ ✫ ✬ ✭ ✮ ✯ ✰ ✱ ✲ ✴ ✵ ✶ ✷ ✸ ✹ ✺ ⁂ ※ ❖ ✠ ✢ ✣ ✤ ✥
## Suits, music and signs
♯	sharp	sharp
♭	flat	flat
♮	natural	natural
♠ ♡ ♢ ♣ ♤ ♥ ♦ ♧ ♩ ♪ ♫ ♬ ☉ ☽ ☾ ♀ ♂ ⚥ ⚬ ⚭ ⚮ ⚯ ⚲
## Circled numbers
⓪ ① ② ③ ④ ⑤ ⑥ ⑦ ⑧ ⑨ ⑩ ⑪ ⑫ ⑬ ⑭ ⑮ ⑯ ⑰ ⑱ ⑲ ⑳

# Text
## Punctuation
§	section	S
¶	paragraph	P
–	en dash	endash
—	em dash	emdash
─	light horizontal line	boxh
│	light vertical line	boxv
╱	light diagonal line
‐ ‑ ‒ ― ‘ ’ ‚ ‛ “ ” „ ‟ • ‣ ⁃ ◦ · … ‰ ‱ † ‡ ¡ ¿ ‼ ⁇ ⁈ ⁉ ⁎ ⁑ ⁕ ※ ‹ › « »
## Accented letters
á à â ä ã å ā ă ą æ ç ć ĉ č ď đ é è ê ë ē ė ę ě ğ ģ í ì î ï ī į ı ĳ ķ ł ľ ļ ñ ń ň ņ ó ò ô ö õ ø ō ő œ ŕ ř ś ŝ š ş ș ß ť ţ ț ú ù û ü ū ŭ ů ű ų ŵ ý ÿ ŷ ź ż ž þ ð
Á À Â Ä Ã Å Ā Æ Ç Ć Č Ď Đ É È Ê Ë Ě Í Î Ï Ł Ñ Ń Ň Ó Ô Ö Õ Ø Ő Œ Ř Ś Š Ş Ș Ť Ț Ú Ü Ů Ű Ý Ÿ Ź Ż Ž Þ Ð ẞ
## Currency
€ £ ¥ ¢ ¤ ₹ ₽ ₩ ₺ ₿ ₪ ₫ ₱ ₴ ₦
## Unicode string literals
😀	grinning face	grinningface
"""

# Characters that no directive includes: ones that most systems draw as
# coloured emoji, and deprecated or compatibility duplicates.
EXCLUDED = set(
    '\u231a\u231b\u23e9\u23ea\u23eb\u23ec\u23f0\u23f3\u25fd\u25fe'  # emoji presentation
    '\u2329\u232a'                                                  # deprecated angle brackets
)

# Holes in the Mathematical Alphanumeric Symbols block, where the letter
# lives in Letterlike Symbols under another name.
HOLES = {'FRAKTUR': 'BLACK-LETTER'}
DIGITS = ['ZERO', 'ONE', 'TWO', 'THREE', 'FOUR', 'FIVE', 'SIX', 'SEVEN', 'EIGHT', 'NINE']
LETTERS = [chr(c) for c in range(ord('A'), ord('Z') + 1)]


def unicode_name(symbol):
    return ' + '.join(unicodedata.name(character) for character in symbol)


def description(symbol):
    """A readable description from the Unicode name: lower case, without
    MATHEMATICAL, and with a capital letter written as one."""
    parts = []
    for character in symbol:
        name = unicodedata.name(character).lower().removeprefix('mathematical ')
        name = re.sub(r'\bcapital ([a-z])$', lambda m: 'capital ' + m.group(1).upper(), name)
        parts.append(name)
    return ' + '.join(parts)


def mathematical(style, kind, name):
    """The mathematical letter or digit of the given style, or the letter
    that fills its hole in the block."""
    try:
        return unicodedata.lookup(f'MATHEMATICAL {style} {kind} {name}')
    except KeyError:
        pass
    if style == 'ITALIC' and kind == 'SMALL' and name == 'H':
        return 'ℎ'
    return unicodedata.lookup(f'{HOLES.get(style, style)} {kind} {name}')


def assigned(first, last):
    for code in range(first, last + 1):
        character = chr(code)
        if unicodedata.category(character) not in ('Cn', 'Mn', 'Me', 'Cc', 'Cf', 'Zs') and character not in EXCLUDED:
            yield character


def code_range(text):
    first, last = re.fullmatch(r'U\+([0-9A-F]{4,5})\.\.U\+([0-9A-F]{4,5})', text).groups()
    return int(first, 16), int(last, 16)


def parse():
    """The categories with their sections, each a list of items: a symbol
    with its description and abbreviations, or a deferred `rest`."""
    categories = []
    for line in TABLE.split('\n'):
        if not line.strip():
            continue
        if line.startswith('## '):
            categories[-1]['sections'].append({'section': line[3:].strip(), 'items': []})
            continue
        if line.startswith('# '):
            categories.append({'category': line[2:].strip(), 'sections': []})
            continue
        items = categories[-1]['sections'][-1]['items']
        words = line.split()
        if '\t' in line:
            symbol, text, *rest = line.split('\t') + ['']
            items.append((symbol, text.strip() or None, (rest[0] if rest else '').split()))
        elif words[0] == 'alphabet':
            kind, prefix = (words[-2], words[-1]) if words[-1] not in ('upper', 'lower', 'digits') else (words[-1], '')
            style = ' '.join(words[1:words.index(kind)])
            if kind == 'digits':
                for digit, name in enumerate(DIGITS):
                    items.append((mathematical(style, 'DIGIT', name), None, [f'{prefix}{name.lower()}'] if prefix else []))
            else:
                for letter in LETTERS:
                    written = letter if kind == 'upper' else letter.lower()
                    items.append((mathematical(style, 'CAPITAL' if kind == 'upper' else 'SMALL', letter), None,
                                  [f'{prefix}{written}'] if prefix else []))
        elif words[0] == 'range':
            items.extend((character, None, []) for character in assigned(*code_range(words[1])))
        elif words[0] == 'rest':
            items.append(('rest', code_range(words[1]), words[2] if len(words) > 2 else None))
        else:
            items.extend((symbol, None, []) for symbol in words)
    return categories


def unicode_math_names():
    """The unicode-math command for each character it names."""
    path = subprocess.run(['kpsewhich', 'unicode-math-table.tex'], capture_output=True, text=True, check=True).stdout.strip()
    names = {}
    for match in re.finditer(r'\\UnicodeMathSymbol\{"([0-9A-F]+)\}\{\\([A-Za-z]+) *\}', Path(path).read_text()):
        names[chr(int(match.group(1), 16))] = match.group(2)
    return names


def build():
    categories = parse()
    placed = {item[0] for category in categories for section in category['sections']
              for item in section['items'] if item[0] != 'rest'}
    for category in categories:
        for section in category['sections']:
            items = []
            for item in section['items']:
                if item[0] != 'rest':
                    items.append(item)
                    continue
                (first, last), pattern = item[1], item[2]
                for character in assigned(first, last):
                    if character not in placed and (pattern is None or re.search(pattern, unicodedata.name(character))):
                        placed.add(character)
                        items.append((character, None, []))
            section['items'] = items

    symbols = {}
    owner = {}
    for category in categories:
        for section in category['sections']:
            for symbol, text, abbreviations in section['items']:
                entry = symbols.setdefault(symbol, {'name': None, 'unicode': unicode_name(symbol), 'abbreviations': []})
                if text:
                    if entry['name']:
                        sys.exit(f'{symbol} is described twice: {entry["name"]!r} and {text!r}')
                    entry['name'] = text
                for name in abbreviations:
                    if owner.get(name, symbol) != symbol:
                        sys.exit(f'\\{name} would type both {owner[name]} and {symbol}')
                    owner[name] = symbol
                    if name not in entry['abbreviations']:
                        entry['abbreviations'].append(name)
    for symbol, name in unicode_math_names().items():
        if symbol in symbols and len(name) > 1 and name not in owner:
            owner[name] = symbol
            symbols[symbol]['abbreviations'].append(name)
    for symbol, entry in symbols.items():
        entry['name'] = entry['name'] or description(symbol)

    layout = []
    for category in categories:
        sections = []
        for section in category['sections']:
            seen = []
            for symbol, _, _ in section['items']:
                if symbol not in seen:
                    seen.append(symbol)
            if seen:
                sections.append({'section': section['section'], 'symbols': seen})
        layout.append({'category': category['category'], 'sections': sections})
    return symbols, layout


def write(symbols, layout, path):
    """One line per symbol and per section, so that the file reads as a table."""
    lines = ['{', '  "symbols": {']
    entries = [f'    {json.dumps(symbol, ensure_ascii=False)}: {json.dumps(entry, ensure_ascii=False)}'
               for symbol, entry in symbols.items()]
    lines.append(',\n'.join(entries))
    lines.append('  },')
    lines.append('  "categories": [')
    blocks = []
    for category in layout:
        sections = ',\n'.join(f'      {json.dumps(section, ensure_ascii=False)}' for section in category['sections'])
        blocks.append(f'    {{"category": {json.dumps(category["category"])}, "sections": [\n{sections}\n    ]}}')
    lines.append(',\n'.join(blocks))
    lines.append('  ]')
    lines.append('}')
    path.write_text('\n'.join(lines) + '\n', encoding='utf-8')


if __name__ == '__main__':
    if sys.version_info < (3, 11):
        sys.exit('Python 3.11 or later is needed')
    symbols, layout = build()
    write(symbols, layout, Path(__file__).with_name('mathematical-symbols.json'))
    print(f'{len(symbols)} symbols, {sum(len(entry["abbreviations"]) for entry in symbols.values())} abbreviations, '
          f'{len(layout)} categories')
