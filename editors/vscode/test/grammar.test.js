'use strict';

const { test, before, after } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const textmate = require('vscode-textmate');
const oniguruma = require('vscode-oniguruma');

let registry;
let grammar;

before(async () => {
  const wasm = fs.readFileSync(require.resolve('vscode-oniguruma/release/onig.wasm'));
  await oniguruma.loadWASM(wasm.buffer.slice(wasm.byteOffset, wasm.byteOffset + wasm.byteLength));
  registry = new textmate.Registry({
    onigLib: Promise.resolve({ createOnigScanner: patterns => new oniguruma.OnigScanner(patterns),
      createOnigString: text => new oniguruma.OnigString(text) }),
    loadGrammar: async name => name === 'source.graded'
      ? JSON.parse(fs.readFileSync(path.join(__dirname, '../graded.tmLanguage.json'), 'utf8')) : null
  });
  const contribution = require('../package.json').contributes.grammars[0];
  const languages = { graded: 1, 'graded-ocaml': 2 };
  const embeddedLanguages = Object.fromEntries(Object.entries(contribution.embeddedLanguages)
    .map(([scope, language]) => [scope, languages[language]]));
  grammar = await registry.loadGrammarWithConfiguration('source.graded', 1, { embeddedLanguages });
});

after(() => registry?.dispose());

/** Follow the tokeniser's state across lines, as the editor does. */
function tokenise(source) {
  let state = textmate.INITIAL;
  return source.split('\n').map(line => {
    const result = grammar.tokenizeLine(line, state);
    state = result.ruleStack;
    return { line, tokens: result.tokens };
  });
}

function scopes(rows, line, fragment) {
  const row = rows.find(row => row.line.includes(line));
  assert.ok(row, `missing line ${line}`);
  const offset = row.line.indexOf(fragment);
  assert.ok(offset >= 0, `missing fragment ${fragment}`);
  return row.tokens.find(token => token.startIndex <= offset && offset < token.endIndex).scopes;
}

test('documentation lines and lemma headers use the new theory syntax', () => {
  const rows = tokenise('/// An⠂optional value. ML Fake : {\n//// A rule.\nML Tools : {} = {}\ndata maybe α = Nothing | Just α\nlemma (at grade I) case_eta [simp]:\n  shows case Nothing Just m = m\nby simp');
  assert.ok(scopes(rows, 'An⠂optional', 'ML').includes('comment.line.documentation.graded'));
  assert.ok(!scopes(rows, 'An⠂optional', 'ML').includes('meta.declaration.ml.graded'));
  assert.ok(scopes(rows, 'A rule', 'rule').includes('comment.line.double-slash.graded'));
  assert.ok(!scopes(rows, 'A rule', 'rule').includes('comment.line.documentation.graded'));
  assert.ok(scopes(rows, 'data maybe', 'data').includes('keyword.control.graded'));
  assert.ok(!scopes(rows, 'data maybe', 'data').includes('meta.declaration.ml.graded'));
  for (const keyword of ['lemma', 'at', 'grade']) {
    assert.ok(scopes(rows, 'lemma (', keyword).includes('keyword.control.graded'));
  }
  assert.ok(scopes(rows, 'shows case', 'shows').includes('keyword.control.graded'));
  const results = tokenise('theorem main: shows T by truth\nproposition p: shows T by truth\ncorollary c: shows T by truth\nexample e: shows T by truth');
  for (const keyword of ['theorem', 'proposition', 'corollary', 'example']) {
    assert.ok(scopes(results, `${keyword} `, keyword).includes('keyword.control.graded'));
  }
  const [continuation] = require('../language-configuration.json').onEnterRules;
  assert.match('  /// A documented item.', new RegExp(continuation.beforeText));
  assert.doesNotMatch('//// A rule.', new RegExp(continuation.beforeText));
  assert.equal(continuation.action.appendText, '/// ');
});

test('indentation follows the library layout of structured proofs', () => {
  const config = require('../language-configuration.json');
  const rule = name => new RegExp(config.indentationRules[name]);
  const classify = line => ({ increase: rule('increaseIndentPattern').test(line), decrease: rule('decreaseIndentPattern').test(line),
    next: rule('indentNextLinePattern').test(line) });
  const enter = line => config.onEnterRules.find(({ beforeText }) => new RegExp(beforeText).test(line))?.action.indent;
  // A block opens after a statement header, proof, next, where and a brace;
  // proof, next, qed, end and a brace close one when typed.
  for (const line of ['lemma (at grade I) case_eta [simp]:', 'theorem (at grade C) schroeder_bernstein:', 'proof',
    '  proof (induct n using natural_induction)', 'notepad proof', '  next', '  moreover {', 'locale Offset = fixes n : nat where'])
    assert.ok(classify(line).increase, line);
  for (const line of ['  proof', '  proof (cases x)', 'qed', '  next', 'end', '  }']) assert.ok(classify(line).decrease, line);
  assert.ok(!classify('theory Example where').increase);
  // A claim awaiting its justification indents only the method below it, so
  // that a nested proof typed there returns to the claim's column, and a
  // method ends the step.
  for (const line of ['  have first: Q', '    then have d ⋅ q ≤ n', '  also have ... = q', 'finally show ?thesis',
    '  from below have x', '  with h show ?thesis', '  obtain N₁ where ∀n. N₁ ≤ n', '  hence P', '    using split'])
    assert.deepEqual(classify(line), { increase: false, decrease: false, next: true }, line);
  for (const line of ['  have h: P by simp', '  show ?thesis using a by auto', '    by simp', '  fix x', '  assume below: d ⋅ q ≤ n',
    '  case (step k)', '  shows P', '  obtains x where P x', '  define F where F = f', '  note rules = first step'])
    assert.deepEqual(classify(line), { increase: false, decrease: false, next: false }, line);
  for (const line of ['    by simp', '  using assms by auto', 'by (induct n) auto']) assert.equal(enter(line), 'outdent', line);
  assert.equal(enter('    using split'), 'none');
  assert.equal(enter('  have first: Q'), undefined);
});

test('words are the identifiers the lexer reads, and brackets that may stand unpaired are not paired', () => {
  const config = require('../language-configuration.json');
  const words = text => text.match(new RegExp(config.wordPattern, 'g'));
  assert.deepEqual(words("x∈A ∧ x' = N₁ ∨ α₁' → Nat.add 12"), ['x', 'A', "x'", 'N₁', "α₁'", 'Nat', 'add', '12']);
  assert.deepEqual(words('λx. f x'), ['x', 'f', 'x']);
  // A combining mark belongs to the letter before it.
  assert.deepEqual(words('R\u0302[x\u0304](R) = θ\u0302'), ['R\u0302', 'x\u0304', 'R', 'θ\u0302']);
  // Intervals such as ]a, b[ and [a, b[ leave square brackets unpaired.
  const pairs = config.autoClosingPairs.map(({ open }) => open);
  assert.deepEqual(config.brackets.map(([open]) => open).sort(), pairs.filter(open => open !== '"').sort());
  assert.ok(!pairs.includes('['));
  for (const pair of config.autoClosingPairs) assert.deepEqual(pair.notIn, ['string', 'comment'], pair.open);
});

test('class contexts and presented lemmas are highlighted', () => {
  const rows = tokenise([
    'class preorder α ⇒ order α where',
    '  satisfying',
    '  antisym : x ≤ y ⇒ y ≤ x ⇒ x = y',
    'instance (at grade I) eq α ⇒ eq (List.list α) where',
    '  def equal : List.list α → List.list α → bool where',
    '    equal = equal_list',
    'fun member : eq α ⇒ α → List.list α → bool where',
    '  member x List.Nil = False',
    'def flip : bool → bool where flip b = negate b',
    'declare flip.def [simp]',
    'lemma (at grade I) chain:',
    '  fixes α : {preorder} and x y z : α',
    '  assumes first : le x y and second : le y z',
    '  shows le x z',
    'by (iprover [preorder.trans, first, second])'
  ].join('\n'));
  for (const [line, fragment] of [
    ['class preorder', 'class'], ['  satisfying', 'satisfying'],
    ['instance (at', 'instance'], ['instance (at', 'where'],
    ['fun member', 'fun'],
    ['def flip', 'def'],
    ['fixes α', 'fixes'], ['fixes α', 'and'],
    ['assumes first', 'assumes'],
    ['shows le x z', 'shows']
  ]) assert.ok(scopes(rows, line, fragment).includes('keyword.control.graded'), `${line}: ${fragment}`);
  // A fact's member component is spelled like a command but names the fact.
  assert.ok(!scopes(rows, 'declare flip', 'def').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'declare flip', 'declare').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'class preorder', '⇒').includes('keyword.operator.graded'));
  assert.ok(scopes(rows, 'fixes α', 'α').includes('variable.parameter.type.graded'));
  assert.ok(scopes(rows, 'by (iprover', 'iprover').includes('support.function.graded'));
  const proved = tokenise('lemma b: shows Zero = Zero by resolution');
  assert.ok(scopes(proved, 'lemma b', 'resolution').includes('support.function.graded'));
  // The forms these replaced are no longer keywords of the language.
  const retired = tokenise('class order α where extends preorder α satisfying\ninstance p nat given (d : q α) where');
  assert.ok(!scopes(retired, 'class order', 'extends').includes('keyword.control.graded'));
  assert.ok(!scopes(retired, 'instance p', 'given').includes('keyword.control.graded'));
});

test('observational codata starts a declaration and ends preceding notation', () => {
  const rows = tokenise('codata stream α where\n  head : α,\n  tail : stream α');
  assert.ok(scopes(rows, 'codata stream', 'codata').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'codata stream', 'where').includes('keyword.control.graded'));
  const functions = tokenise('notation zero : "z" at 1001 = Zero\ncofun repeat : nat → stream nat where\n  head (repeat x) = x\nproductivity proof\nqed');
  assert.ok(scopes(functions, 'cofun repeat', 'cofun').includes('keyword.control.graded'));
  assert.ok(!scopes(functions, 'cofun repeat', 'cofun').includes('meta.declaration.notation.graded'));
  const partial = tokenise('partial fun half : nat → nat where\n  half n = half n\ndef partial : nat → nat where partial n = n');
  assert.ok(scopes(partial, 'partial fun', 'partial').includes('keyword.control.graded'));
  assert.ok(!scopes(partial, 'def partial', 'partial').includes('keyword.control.graded'));
  assert.ok(scopes(functions, 'productivity proof', 'productivity').includes('keyword.control.graded'));
});

test('adopting deriving requests end preceding notation and bind comma-separated operations', () => {
  const rows = tokenise('notation zero : "z" at 1001 = Zero\nderiving (map, related) for List.list where\n  map = List.map,\n  related = Relation.related\nusing List.map.simps Relation.related.simps');
  assert.ok(scopes(rows, 'deriving (map', 'deriving').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'deriving (map', 'where').includes('keyword.control.graded'));
  assert.ok(!scopes(rows, 'deriving (map', 'deriving').includes('meta.declaration.notation.graded'));
  assert.ok(scopes(rows, 'using List.map.simps', 'using').includes('keyword.control.graded'));
});

test('derivation declarations and deriving clauses and commands are keywords', () => {
  const rows = tokenise('derivation eq by structural_equality where\n  truth = True\nusing lift.simps\ndata suit = Clubs | Spades\n  deriving eq\nderiving (at grade C) eq for wrapper');
  assert.ok(scopes(rows, 'derivation eq', 'derivation').includes('keyword.control.graded'));
  assert.ok(scopes(rows, '  deriving eq', 'deriving').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'deriving (at', 'deriving').includes('keyword.control.graded'));
});

test('register declarations are contextual and keep ordinary names', () => {
  const rows = tokenise('register separation_entailment where\n  star = conjunction\nusing frame\nfun register : nat → nat where\n  register n = n');
  assert.ok(scopes(rows, 'register separation_entailment', 'register').includes('keyword.control.graded'));
  assert.ok(!scopes(rows, '  register n', 'register').includes('keyword.control.graded'));
});

test('reflection interface headers are contextual and keep ordinary labels', () => {
  const rows = tokenise('reflection words : string by string where {\n  checker = checked, interpretation = valid, soundness = soundness\n}\nlemma reflection: shows P ⇒ P\nby (intro; assumption)\nnative_mapping flags : bool where\n  boolean False True\n  reflection lift');
  assert.ok(scopes(rows, 'reflection words', 'reflection').includes('keyword.control.graded'));
  assert.ok(!scopes(rows, 'lemma reflection:', 'reflection').includes('keyword.control.graded'));
  assert.ok(!scopes(rows, '  reflection lift', 'reflection').includes('keyword.control.graded'));
});

test('structure declarations use the renamed keyword and comma-separated fields', () => {
  const rows = tokenise('structure point α =\n  x : α,\n  y : α');
  assert.ok(scopes(rows, 'structure point', 'structure').includes('keyword.control.graded'));
  const retired = tokenise('record point α = x : α');
  assert.ok(!scopes(retired, 'record point', 'record').includes('keyword.control.graded'));
});

test('headings end ML declarations and keep the rest of the line literal', () => {
  const rows = tokenise('ML Tools : {} = {}\nsection Definitions ML /// " /* {\nsubsection Laws\nsubsubsection Identity\nlemma ok: shows T by truth');
  for (const keyword of ['section', 'subsection', 'subsubsection']) {
    assert.ok(scopes(rows, `${keyword} `, keyword).includes('keyword.control.graded'));
    assert.ok(!scopes(rows, `${keyword} `, keyword).includes('meta.declaration.ml.graded'));
  }
  for (const fragment of ['ML', '///', '"', '/*', '{']) {
    assert.ok(scopes(rows, 'Definitions', fragment).includes('markup.heading.graded'));
  }
  assert.ok(scopes(rows, 'lemma ok', 'lemma').includes('keyword.control.graded'));
});

test('nested Rust comments and strings do not open embedded OCaml', () => {
  const rows = tokenise('/* outside /* ML Fake : { */ still commented */\nnotation n : "ML" at 1001 = T\nlemma ok: shows T by truth');
  assert.ok(scopes(rows, 'outside', 'Fake').includes('comment.block.graded'));
  assert.ok(scopes(rows, 'notation', 'ML').includes('string.quoted.double.graded'));
  assert.ok(scopes(rows, 'lemma', 'lemma').includes('keyword.control.graded'));
  assert.ok(!scopes(rows, 'lemma', 'lemma').includes('meta.declaration.ml.graded'));
});

test('OCaml strings, characters, records and nested comments preserve block boundaries', () => {
  const rows = tokenise(String.raw`ML Tools : {
  val f : 'a -> 'a
} = {
  (* outer (* } *) "*)" still_comment *)
  let string = "} // not a comment"
  let character = '}'
  let quoted = {tag| } (* not a comment *) |tag}
  let extension = {%foo tag| } |tag}
  let record = { field = { inner = 1 } }
  let f x = x
}
lemma ok: shows T by truth`);
  for (const [line, fragment, scope] of [
    ['val f', 'val', 'keyword.control.ocaml'],
    ['still_comment', 'still_comment', 'comment.block.ocaml'],
    ['let string', '//', 'string.quoted.double.ocaml'],
    ['let character', "'}'", 'constant.character.ocaml'],
    ['let quoted', 'not a comment', 'string.quoted.other.ocaml'],
    ['let extension', '} |tag}', 'string.quoted.other.ocaml'],
    ['let f', 'let', 'keyword.control.ocaml']
  ]) assert.ok(scopes(rows, line, fragment).includes(scope), `${line}: ${scope}`);
  assert.ok(!scopes(rows, 'lemma', 'lemma').includes('meta.embedded.block.ocaml'));
  assert.ok(scopes(rows, 'lemma', 'lemma').includes('keyword.control.graded'));
});

test('antiquotations switch back to mathematical syntax and nest set-builder braces', () => {
  const rows = tokenise(String.raw`ML Tools : {} = {
  let t = @{term {x | /* } */ x = x}}
  let p = @{term // } ignored
    T}
  let q = @{type α -> α}
  let documented = @{term /// } ignored
    T}
  let f = @{thms facts}
  let after = 1
}
lemma ok: shows T by truth`);
  assert.ok(scopes(rows, 'let t', '/*').includes('comment.block.graded'));
  assert.ok(scopes(rows, 'let p', '//').includes('comment.line.double-slash.graded'));
  assert.ok(scopes(rows, 'let q', 'α').includes('variable.parameter.type.graded'));
  assert.ok(scopes(rows, 'let documented', 'ignored').includes('comment.line.documentation.graded'));
  assert.ok(scopes(rows, 'let f', 'thms').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'let after', 'let').includes('keyword.control.ocaml'));
  assert.ok(!scopes(rows, 'let after', 'let').includes('meta.embedded.inline.graded'));
  assert.ok(!scopes(rows, 'lemma', 'lemma').includes('meta.embedded.block.ocaml'));
});

test('incomplete OCaml blocks retain their language and new proof syntax is highlighted', () => {
  const rows = tokenise('notation literals : "[" xs:0 separated by ";" "]" at 1001 = fold Cons Nil xs\nlemma law: shows T by subst [known]\nML Tools : {} = {\n  let pending =');
  assert.ok(scopes(rows, 'notation', 'separated').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'notation', 'fold').includes('keyword.control.graded'));
  const shorthand = tokenise('notation addition : infixl "+" | "plus" at 8 = add');
  assert.ok(scopes(shorthand, 'notation', 'infixl').includes('keyword.control.graded'));
  const production = tokenise('syntax more : components ::= x:0 "," rest:components');
  assert.ok(scopes(production, 'syntax', 'syntax').includes('keyword.control.graded'));
  const bounded = tokenise('notation ball : "∀" binders x over body "∈" s:7 "." body:0 at 0 = ∀x. x ∈ s ⇒ body');
  assert.ok(scopes(bounded, 'notation', 'over').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'lemma', 'subst').includes('support.function.graded'));
  assert.ok(scopes(rows, 'pending', 'let').includes('keyword.control.ocaml'));
});

test('embedded language IDs select OCaml comments and switch back inside antiquotations', () => {
  const line = 'ML Tools : {} = { let term = @{term T} } lemma ok: shows T by truth';
  const { tokens } = grammar.tokenizeLine2(line);
  function language(fragment) {
    const offset = line.indexOf(fragment);
    let index = 0;
    while (index + 2 < tokens.length && tokens[index + 2] <= offset) index += 2;
    // TextMate encodes the language ID in the low byte of token metadata.
    return tokens[index + 1] & 0xff;
  }
  assert.equal(language('ML'), 1);
  assert.equal(language('let'), 2);
  assert.equal(language('T}'), 1);
  assert.equal(language('lemma'), 1);
});

test('rule sections are keywords only where they introduce a section', () => {
  const rows = tokenise([
    'by (simp add: append_nil del: map_id)',
    'by (auto simp: le_nat.def intro!: subset_refl dest: add_antisym)',
    'by (blast (depth 12) elim!: absurd)',
    'by (clarsimp intro: r); by (fastforce); by (safe); by (clarify); by (drule d); by (ring)',
    'lemma (at grade I) only: shows add by simp'
  ].join('\n'));
  for (const [line, fragment] of [
    ['simp add', 'add'], ['simp add', 'del'],
    ['auto simp', 'simp'], ['auto simp', 'intro!'], ['auto simp', 'dest'],
    ['blast (depth', 'elim!']
  ]) assert.ok(scopes(rows, line, fragment).includes('keyword.other.graded'), `${line}: ${fragment}`);
  // The method keeps its own scope; only the word before the colon is a section.
  assert.ok(scopes(rows, 'simp add', 'simp').includes('support.function.graded'));
  for (const method of ['clarsimp', 'fastforce', 'safe', 'clarify', 'drule', 'ring']) {
    assert.ok(scopes(rows, 'by (clarsimp', method).includes('support.function.graded'), method);
  }
  // A lemma header ends in a colon too, and names there are the author's.
  assert.ok(!scopes(rows, 'lemma (at grade I) only', 'only').includes('keyword.other.graded'));
  assert.ok(!scopes(rows, 'lemma (at grade I) only', 'add').includes('keyword.other.graded'));
});

test('term abbreviations keep their scope even when named like commands', () => {
  const rows = tokenise('notepad proof\nlet ?value = x\nhave h : ?case ∧ ?value by assumption\npresume later : T\nalso have next_value : ... = z by simp');
  assert.ok(scopes(rows, 'notepad proof', 'notepad').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'let ?value', 'let').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'presume later', 'presume').includes('keyword.control.graded'));
  for (const [line, text] of [['let ?value', '?value'], ['have h', '?case'], ['also have', '...']]) {
    assert.ok(scopes(rows, line, text).includes('variable.other.abbreviation.graded'));
    assert.ok(!scopes(rows, line, text).includes('keyword.control.graded'));
  }
});

test('obtains headers distinguish result clauses from method rule sections', () => {
  const rows = tokenise('lemma intro: obtains x : nat where x = Zero\nproof\n  show ?thesis by (rule that[of Zero]; refl)\nqed');
  assert.ok(scopes(rows, 'lemma intro', 'obtains').includes('keyword.control.graded'));
  assert.ok(!scopes(rows, 'lemma intro', 'intro').includes('keyword.other.graded'));
});

test('fact case annotations are highlighted only in transformation position', () => {
  const rows = tokenise('lemmas induction = nat.induct[case_names base step]\nlemmas renamed = induction[of P, case_names base step]\nlemma case_names: shows T by truth');
  for (const line of ['lemmas induction', 'lemmas renamed']) {
    assert.ok(scopes(rows, line, 'case_names').includes('keyword.other.graded'));
  }
  assert.ok(!scopes(rows, 'lemma case_names', 'case_names').includes('keyword.other.graded'));
});

test('selected and nested fact pipelines retain transformation highlighting', () => {
  const rows = tokenise('by exact rules(2)[OF premises(1)[of x]][where y = z, symmetric]\nby (simp only: equations(2)[symmetric][simplified rewrites])');
  for (const word of ['OF', 'of', 'where', 'symmetric']) {
    assert.ok(scopes(rows, 'by exact', word).includes('keyword.other.graded'), word);
  }
  for (const word of ['symmetric', 'simplified']) {
    assert.ok(scopes(rows, 'by (simp', word).includes('keyword.other.graded'), word);
  }
});

/** The quoted words of src/language/keywords.ml between two of its bindings. */
function keywordWords(from, to) {
  const source = fs.readFileSync(path.join(__dirname, '../../../src/language/keywords.ml'), 'utf8');
  const start = from ? source.indexOf(`let ${from} `) : 0;
  const end = to ? source.indexOf(`let ${to} `) : source.length;
  assert.ok(start >= 0 && end > start, `keywords.ml has no ${from} before ${to}`);
  return [...new Set([...source.slice(start, end).matchAll(/"([A-Za-z_]+)"/g)].map(match => match[1]))];
}

/** A declaration beginning with a word, in the form that makes a contextual command word one. */
function header(word) {
  if (word === 'reflection') return 'reflection x : prop by fixture where {}';
  if (word === 'register') return 'register fixture where role = x';
  return `${word} x`;
}

test('every word the language reserves is highlighted as a keyword', () => {
  const words = keywordWords();
  assert.ok(words.includes('lemma') && words.includes('else'));
  for (const word of words) {
    const rows = tokenise(header(word));
    assert.ok(scopes(rows, word, word).includes('keyword.control.graded'), word);
  }
});

test('every command ends an ML declaration', () => {
  const commands = keywordWords('statements', 'proof_steps');
  assert.ok(commands.includes('sublocale') && commands.includes('lemmas'));
  // A following ML declaration begins a new one of its own.
  for (const command of commands.filter(command => command !== 'ML')) {
    const rows = tokenise(`ML Tools : {} = {}\n${header(command)}`);
    const line = rows[1].line;
    assert.ok(!scopes(rows, line, command).includes('meta.declaration.ml.graded'), command);
    assert.ok(scopes(rows, line, command).includes('keyword.control.graded'), command);
  }
});

/** The proof methods src/proof/proof_method.ml documents, and the words its rule sections begin with. */
function methodWords() {
  const source = fs.readFileSync(path.join(__dirname, '../../../src/proof/proof_method.ml'), 'utf8');
  const table = source.match(/^let methods = \[\n([\s\S]*?)^\]/m);
  const sections = source.match(/^let sections = \[([^\]]*)\]/m);
  assert.ok(table && sections, 'proof_method.ml has no method table or sections list');
  // A refinement can list quoted case labels before the method name.
  const entries = table[1].match(/^  (?:nullary|parsed|searched)\b.*/gm);
  const methods = entries.map(entry => {
    const name = entry.replace(/\[[^\]\n]*\]/g, '').match(/"([A-Za-z_]+)"/);
    assert.ok(name, entry);
    return name[1];
  });
  return { methods,
    sections: [...sections[1].matchAll(/"([A-Za-z_]+)"/g)].map(match => match[1]) };
}

test('every proof method and rule section word is highlighted', () => {
  const { methods, sections } = methodWords();
  assert.ok(methods.includes('evaluate') && methods.includes('coinduct') && sections.includes('flip'));
  for (const method of methods) {
    const rows = tokenise(`by (${method} x)`);
    assert.ok(scopes(rows, 'by', method).includes('support.function.graded'), method);
  }
  for (const section of sections) {
    const rows = tokenise(`by (auto ${section}: x)`);
    assert.ok(scopes(rows, 'by', `${section}:`).includes('keyword.other.graded'), section);
  }
});

test('term keywords, the binder and type variables have their own scopes', () => {
  const rows = tokenise('lemma l: shows (if b then x else y) = (case n of Zero ⇒ x) ∧ (let z = x in z) = (λv. v) (ɑ : α)');
  for (const word of ['if', 'then', 'else', 'case', 'of', 'let', 'in']) {
    const offset = rows[0].line.search(new RegExp(`(?<![A-Za-z_])${word}(?![A-Za-z_])`));
    const token = rows[0].tokens.find(token => token.startIndex <= offset && offset < token.endIndex);
    assert.ok(token.scopes.includes('keyword.control.graded'), word);
  }
  const offset = rows[0].line.indexOf('λ');
  const binder = rows[0].tokens.find(token => token.startIndex <= offset && offset < token.endIndex).scopes;
  assert.ok(binder.includes('keyword.operator.graded'));
  assert.ok(!binder.includes('variable.parameter.type.graded'));
  assert.ok(!scopes(rows, 'lemma l', 'ɑ').includes('variable.parameter.type.graded'));
  assert.ok(scopes(rows, 'lemma l', 'α').includes('variable.parameter.type.graded'));
});

test('notation words are keywords only inside a notation declaration', () => {
  const rows = tokenise('notation literals : "[" xs:0 separated by ";" "]" at 1001 = fold Cons Nil xs\nlemma fold_nil: shows fold f Nil z = z by simp\ndef prefix : list α → bool where prefix xs = over xs');
  assert.ok(scopes(rows, 'notation literals', 'fold').includes('keyword.control.graded'));
  for (const [line, word] of [['lemma fold_nil', 'fold'], ['shows fold', 'fold'], ['def prefix', 'prefix'], ['def prefix', 'over']]) {
    assert.ok(!scopes(rows, line, word).includes('keyword.control.graded'), `${line}: ${word}`);
  }
});

test('subscript digits and primes continue an identifier', () => {
  const rows = tokenise([
    'lemma sub₁: shows ∃N₁. P N₁',
    'proof',
    '  obtain N₁ where first₁: ∀n. N₁ ≤ n',
    '  fix x₀ case₁ of₂ case\' by₁',
    '  have h: A₁.b = Nat.c by simp',
    'qed'
  ].join('\n'));
  const keyword = (line, fragment) => scopes(rows, line, fragment).includes('keyword.control.graded');
  assert.ok(keyword('obtain N₁', 'obtain'));
  assert.ok(keyword('obtain N₁', 'where'));
  assert.ok(keyword('fix x₀', 'fix'));
  for (const name of ['case₁', 'of₂', "case'", 'by₁'])
    assert.ok(!keyword('fix x₀', name), name);
  assert.ok(!keyword('lemma sub₁', 'sub₁'));
  assert.ok(scopes(rows, 'have h', 'A₁').includes('entity.name.namespace.graded'));
  assert.ok(scopes(rows, 'have h', 'Nat').includes('entity.name.namespace.graded'));
  assert.ok(keyword('have h', 'by'));
});

test('as and public are keywords after an import theory, and are otherwise names', () => {
  const rows = tokenise([
    'theory Algebra where',
    'import Algebra.BigOperators public',
    'open import Algebra.Ring as R public',
    'import Algebra.Field as F',
    'def public : bool where public = True',
    'lemma named: fixes as : prop shows as ⇒ as by simp'
  ].join('\n'));
  const keyword = (line, fragment) => scopes(rows, line, fragment).includes('keyword.control.graded');
  assert.ok(keyword('import Algebra.BigOperators', 'import'));
  assert.ok(keyword('import Algebra.BigOperators', 'public'));
  assert.ok(scopes(rows, 'import Algebra.BigOperators', 'Algebra').includes('entity.name.namespace.graded'));
  for (const word of ['open', 'import', 'as', 'public'])
    assert.ok(keyword('open import Algebra.Ring', word), word);
  assert.ok(keyword('import Algebra.Field', 'as'));
  assert.ok(!keyword('def public', 'public'));
  assert.ok(!keyword('lemma named', 'as'));
});

test('induct clauses and termination orders are keywords only in their positions', () => {
  const rows = tokenise([
    'lemma one: shows P n by (induct n arbitrary: m)',
    'lemma two: shows P n by (induct rule: nat_induct taking (λn. P n))',
    'lemma rule: shows taking ⇒ arbitrary by (simp add: rule)',
    'termination relation (measure (λ(a, b). b))'
  ].join('\n'));
  const other = (line, fragment) => scopes(rows, line, fragment).includes('keyword.other.graded');
  assert.ok(scopes(rows, 'lemma one', 'induct').includes('support.function.graded'));
  assert.ok(other('lemma one', 'arbitrary'));
  assert.ok(other('lemma two', 'rule'));
  assert.ok(other('lemma two', 'taking'));
  assert.ok(scopes(rows, 'lemma two', 'λn').includes('keyword.operator.graded'));
  assert.ok(scopes(rows, 'lemma two', 'nat_induct').every(scope => !scope.startsWith('keyword')));
  for (const word of ['rule', 'taking', 'arbitrary'])
    assert.ok(!other('lemma rule', word), word);
  assert.ok(other('termination relation', 'relation'));
});


test('rich pattern declarations and suffixes are highlighted', () => {
  const rows = tokenise('pattern Present x : maybe α = Just x\nfun pick : list bool → bool where\n  pick ((x # xs) as whole) when x = True |\n  pick _ = False');
  assert.ok(scopes(rows, 'pattern Present', 'pattern').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'as whole', 'as').includes('keyword.other.graded'));
  assert.ok(scopes(rows, 'when x', 'when').includes('keyword.other.graded'));
});

test('type aliases are declarations and end the preceding notation scope', () => {
  const rows = tokenise('notation n : "n" at 1001 = T\nalias continuation α = (α → prop) → prop\nlemma use: shows T by truth');
  assert.ok(scopes(rows, 'alias continuation', 'alias').includes('keyword.control.graded'));
  assert.ok(scopes(rows, 'alias continuation', 'α').includes('variable.parameter.type.graded'));
  assert.ok(!scopes(rows, 'alias continuation', 'continuation').includes('meta.notation.graded'));
});

test('explicit constant names retain their function scope', () => {
  const rows = tokenise('shows @Order.le d x x');
  assert.ok(scopes(rows, 'shows @Order', '@').includes('keyword.operator.graded'));
  assert.ok(scopes(rows, 'shows @Order', 'Order.le').includes('entity.name.function.graded'));
});

test('primed and subscripted type parameters keep their complete type scope', () => {
  const rows = tokenise("alias arrow α₁' β'' = α₁' → β''");
  for (const name of ["α₁'", "β''"]) {
    assert.ok(scopes(rows, 'alias arrow', name).includes('variable.parameter.type.graded'));
  }
});

test('character literals hold one character or escape and never open a string', () => {
  const rows = tokenise([
    "have quote: ('\"' == 'b') = False",
    "  by (simp only: x' α')",
    "def apostrophe : char where apostrophe = '\\''",
    "lemma escapes: shows \"it\\'s\" = s"
  ].join('\n'));
  for (const literal of ["'\"'", "'b'"]) assert.ok(scopes(rows, 'have quote', literal).includes('string.quoted.single.graded'), literal);
  assert.ok(!scopes(rows, 'have quote', '== ').some(scope => scope.startsWith('string')));
  assert.ok(scopes(rows, 'by (simp', 'by').includes('keyword.control.graded'));
  for (const name of ["x'", "α'"]) assert.ok(!scopes(rows, 'by (simp', name).some(scope => scope.startsWith('string')), name);
  assert.ok(scopes(rows, 'def apostrophe', "\\'").includes('constant.character.escape.graded'));
  assert.ok(scopes(rows, 'lemma escapes', "\\'").includes('constant.character.escape.graded'));
  assert.ok(!scopes(rows, 'lemma escapes', "\\'").includes('invalid.illegal.escape.graded'));
});

test('the bound of a binder before its dot is not a qualifier', () => {
  const rows = tokenise('shows ∀x ∈ A. x ∈ Set.univ ∧ (∃y ∈ B.y = x)');
  assert.ok(!scopes(rows, 'shows', 'A.').includes('entity.name.namespace.graded'));
  assert.ok(scopes(rows, 'shows', 'Set').includes('entity.name.namespace.graded'));
  // The lexer reads B.y as a qualified name, and so does the grammar.
  assert.ok(scopes(rows, 'shows', 'B.y').includes('entity.name.namespace.graded'));
});

test('snippets follow the library layout and notation', () => {
  const snippets = require('../snippets.json');
  for (const [name, { body }] of Object.entries(snippets)) {
    // Placeholders stand for their default text.
    const lines = body.map(line => line.replace(/\$\{\d+\|([^,|]*)[^}]*\}/g, '$1').replace(/\$\{\d+:([^}]*)\}/g, '$1').replace(/\$\d+/g, ''));
    const statement = lines.filter(line => /^\s*(?:fixes|assumes|shows|obtains|and)\b/.test(line));
    // The right edges of the statement keywords align, the longest two columns in.
    assert.ok(new Set(statement.map(line => /^\s*\w+/.exec(line)[0].length)).size <= 1, name);
    if (statement.length) assert.equal(Math.min(...statement.map(line => line.search(/\S/))), 2, name);
    assert.doesNotMatch(lines.join('\n'), /\(at grade I\)|\bnat\b|\bZero\b/, name);
  }
});
