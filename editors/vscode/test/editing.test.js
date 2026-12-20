'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const { expansion, unicode, typedExpansions, registerEditing, documentationBefore, headingBefore, insideOtherLanguage } = require('../editing');

/** A document holding [text], as VS Code presents it. */
function documentOf(text, uri = 'file:///work/Test.grd') {
  const lines = text.split('\n');
  return {
    uri: { toString: () => uri }, languageId: 'graded', getText: () => text,
    lineAt: line => ({ text: lines[line] }),
    positionAt: offset => {
      const before = text.slice(0, offset).split('\n');
      return { line: before.length - 1, character: before.at(-1).length };
    }
  };
}

/** The changes typing [inserted] at each offset of [before] reports, last first as VS Code orders them. */
function typing(before, inserted) {
  const changes = inserted.map(([rangeOffset, text]) => ({ rangeOffset, rangeLength: 0, text })).sort((a, b) => b.rangeOffset - a.rangeOffset);
  let after = before;
  for (const { rangeOffset, text } of changes) after = after.slice(0, rangeOffset) + text + after.slice(rangeOffset);
  return { document: documentOf(after), changes };
}

test('typing at several cursors expands the abbreviation before each', () => {
  const before = 'a \\alpha\nb \\beta\nc';
  const { document, changes } = typing(before, [[8, ' '], [16, ' ']]);
  assert.equal(document.getText(), 'a \\alpha \nb \\beta \nc');
  assert.deepEqual(typedExpansions(document, changes), [{ line: 1, start: 2, length: 5, symbol: 'β' },
    { line: 0, start: 2, length: 6, symbol: 'α' }]);
});

test('an auto-closed pair and a line break end an abbreviation as a typed character does', () => {
  const pair = typing('p \\neg', [[6, '()']]);
  assert.deepEqual(typedExpansions(pair.document, pair.changes), [{ line: 0, start: 2, length: 4, symbol: '¬' }]);
  const enter = typing('  have x \\in\n', [[12, '\n    ']]);
  assert.deepEqual(typedExpansions(enter.document, enter.changes), [{ line: 0, start: 9, length: 3, symbol: '∈' }]);
  const documented = typing('/// the \\alpha', [[14, '\n/// ']]);
  assert.deepEqual(typedExpansions(documented.document, documented.changes), [{ line: 0, start: 8, length: 6, symbol: 'α' }]);
});

test('a paste is left alone, even beside typing', () => {
  const pasted = typing('x ', [[2, '\\alpha ']]);
  assert.deepEqual(typedExpansions(pasted.document, pasted.changes), []);
  const mixed = typing('\\alpha\n', [[6, ' '], [7, '\\beta ']]);
  assert.deepEqual(typedExpansions(mixed.document, mixed.changes), []);
});

test('a string keeps its escapes and an ML block its OCaml, while other names still expand', () => {
  const expands = text => { const { document, changes } = typing(text, [[text.length, ' ']]); return typedExpansions(document, changes).length === 1; };
  assert.equal(expands('"\\forall'), true, 'a notation string can be written with abbreviations');
  assert.equal(expands('"\\nu'), false, 'a newline and a letter');
  assert.equal(expands('"\\to'), false, 'a tab and a letter');
  assert.equal(expands('"\\\\alpha'), false, 'an escaped backslash');
  assert.equal(expands('"a" \\nu'), true, 'after the string has closed');
  assert.equal(expands('// "\\nu'), true, 'a quotation mark in a comment opens no string');
  assert.equal(expands('ML\n  let f = \\alpha'), false);
  assert.equal(expands('ML\n  let f = 1\nlemma a: \\alpha'), true, 'the next declaration ends the block');
});

test('an expansion refused because more text arrived is made again while its source is still there', async () => {
  const handlers = {};
  const { document, changes } = typing('\\alpha', [[6, ' ']]);
  let refusals = 2, attempts = 0;
  const editor = { document, edit: build => { build({ replace() {} }); attempts++; return Promise.resolve(refusals-- <= 0); } };
  registerEditing({
    Range: class {}, Position: class {},
    window: { activeTextEditor: editor },
    languages: { registerCompletionItemProvider: () => ({}) },
    workspace: { getWorkspaceFolder: () => undefined, getConfiguration: () => ({ get: () => true }),
      onDidChangeConfiguration: () => ({}), onDidChangeTextDocument: handler => { handlers.change = handler; return {}; } }
  });
  handlers.change({ document, contentChanges: changes });
  await new Promise(resolve => setImmediate(resolve));
  assert.equal(attempts, 3);
  // Once the abbreviation has gone, there is nothing to expand.
  attempts = 0; refusals = 9;
  const line = document.lineAt(0);
  const lineAt = document.lineAt;
  document.lineAt = number => { if (attempts) return { text: 'something else' }; return lineAt.call(document, number) ?? line; };
  handlers.change({ document, contentChanges: changes });
  await new Promise(resolve => setImmediate(resolve));
  assert.equal(attempts, 1);
});

test('expansion reads the setting for the document\'s folder once, and leaves undo and redo alone', () => {
  const handlers = {};
  const reads = [];
  const edits = [];
  let setting = true;
  const { document, changes } = typing('\\alpha', [[6, ' ']]);
  const options = [];
  const editor = { document, edit: (build, option) => { options.push(option); build({ replace: (range, text) => edits.push({ range, text }) }); } };
  const vscode = {
    Range: class { constructor(line, character, endLine, endCharacter) { Object.assign(this, { line, character, endLine, endCharacter }); } },
    Position: class {},
    window: { activeTextEditor: editor },
    languages: { registerCompletionItemProvider: () => ({}) },
    workspace: {
      getWorkspaceFolder: () => ({ uri: { toString: () => 'file:///work' } }),
      getConfiguration: (section, scope) => { reads.push([section, scope]); return { get: () => setting }; },
      onDidChangeConfiguration: handler => { handlers.configuration = handler; return {}; },
      onDidChangeTextDocument: handler => { handlers.change = handler; return {}; }
    }
  };
  registerEditing(vscode);
  for (let i = 0; i < 3; ++i) handlers.change({ document, contentChanges: changes });
  assert.equal(edits.length, 3);
  assert.deepEqual(edits[0].text, 'α');
  // Undoing an expansion gives back what was typed, not nothing.
  assert.equal(options[0].undoStopBefore, true);
  assert.deepEqual(reads, [['graded', document.uri]]);
  handlers.change({ document, contentChanges: changes, reason: 1 });
  handlers.change({ document, contentChanges: changes, reason: 2 });
  assert.equal(edits.length, 3);
  setting = false;
  handlers.configuration({ affectsConfiguration: name => name === 'graded.abbreviations' });
  handlers.change({ document, contentChanges: changes });
  assert.equal(edits.length, 3);
  assert.equal(reads.length, 2);
});

test('an abbreviation expands when a non-letter follows it', () => {
  assert.deepEqual(expansion('∀x : \\alpha '), { start: 5, length: 6, symbol: 'α' });
  assert.deepEqual(expansion('p \\Rightarrow('), { start: 2, length: 11, symbol: '⇒' });
  assert.deepEqual(expansion('x \\in.'), { start: 2, length: 3, symbol: '∈' });
});

test('a subscript digit expands as soon as its digit is typed', () => {
  assert.deepEqual(expansion('obtain N\\_1'), { start: 8, length: 3, symbol: '₁' });
  assert.deepEqual(expansion('fix x\\_0'), { start: 5, length: 3, symbol: '₀' });
  assert.deepEqual(expansion('a₁\\_9'), { start: 2, length: 3, symbol: '₉' });
  assert.equal(expansion('x\\_'), null);
  assert.equal(expansion('x\\_q'), null);
  for (let digit = 0; digit <= 9; digit++)
    assert.equal(unicode[`_${digit}`], String.fromCodePoint(0x2080 + digit));
});

test('an abbreviation still being typed, or unknown, is left alone', () => {
  assert.equal(expansion('x \\in'), null);
  assert.equal(expansion('x \\inte'), null);
  assert.equal(expansion('\\nosuchsymbol '), null);
  assert.equal(expansion('"\\n"'), null);
  assert.equal(expansion('"\\\\/"'), null);
});

test('abbreviations are not expanded in the TeX of documentation, where they are TeX commands', () => {
  const at = (source, marker = '|') => {
    const lines = source.split('\n');
    const line = lines.findIndex(text => text.includes(marker));
    const character = lines[line].indexOf(marker);
    lines[line] = lines[line].replace(marker, '');
    const documentation = documentationBefore(index => lines[index], line, character);
    return documentation !== null && insideOtherLanguage(documentation);
  };
  assert.ok(at('/// The mean $|\\hat{x}$'));
  assert.ok(at('  /// so $a |\\not\\in A$'));
  assert.ok(at('/// Display maths\n/// $$\\sum_{i} x_i\n/// = |\\sqrt{y}$$'));
  assert.ok(at('/// `x ∈ A` and $|\\overline{z}$'));
  assert.ok(!at('/// The symbol `|\\hat` in code'));
  assert.ok(!at('/// After $x$ comes |\\alpha'));
  assert.ok(!at('/// A price of \\$5 and |\\alpha'));
  assert.ok(!at('/// `$` in code, then |\\alpha'));
  assert.ok(!at('lemma l: shows |\\alpha'));
  assert.ok(!at('//// $ not documentation |\\alpha'));
  assert.ok(!at('/// $$a$$\n/// then |\\alpha'));
  // A figure's TeX is left alone while its fence is open, and its dollars
  // say nothing about the prose after it.
  assert.ok(at('/// A figure.\n/// ```tikz\n/// \\node at (0, 0) {$x |\\in A$};'));
  assert.ok(at('/// ```tikz\n/// \\draw (0, 0) -- (1, 1);\n/// |\\le'));
  assert.ok(at('/// ~~~~interactive\n/// ```\n/// |\\pi'));
  assert.ok(!at('/// ```tikz\n/// \\node {$x$; $y$};\n/// ```\n/// After the figure |\\alpha'));
  assert.ok(!at('/// ```tikz\n/// \\node {$x};\n/// ```\n/// After the figure |\\alpha'));
  assert.ok(at('/// ```tikz\n/// \\node {x};\n/// ```\n/// Then $|\\in$'));
  // Graded source, fenced with or without its language, takes abbreviations.
  assert.ok(!at('/// ```graded\n/// lemma l: shows |\\alpha'));
  assert.ok(!at('/// ```\n/// lemma l: shows |\\alpha'));
});

test('abbreviations are not expanded in the TeX of a heading\'s title', () => {
  const at = source => {
    const character = source.indexOf('|');
    const heading = headingBefore(source.replace('|', ''), character);
    return heading !== null && insideOtherLanguage(heading);
  };
  assert.ok(at('section The series $E_|\\infty$'));
  assert.ok(at('  subsubsection Order of $|\\le$'));
  assert.ok(!at('section The series $E_2$ and |\\alpha'));
  assert.ok(!at('lemma section_law: shows $|\\alpha'));
  assert.equal(headingBefore('section', 7), null);
});

test('the palette has every character, and every notation, that the library uses', () => {
  const { symbols } = require('../mathematical-symbols');
  const path = require('node:path');
  const fs = require('node:fs');
  // Include new theories and omit deleted paths during source moves. Ignore
  // research snapshots and other ignored copies, which may use characters
  // the library does not.
  const library = path.join(__dirname, '../../../src/mathematics');
  const listed = require('node:child_process').spawnSync('git', ['ls-files', '--cached', '--others', '--exclude-standard', '-z', '--', '*.grd'], { cwd: library, encoding: 'utf8' });
  assert.equal(listed.status, 0, listed.stderr);
  const files = listed.stdout.split('\0').filter(Boolean).map(file => path.join(library, file)).filter(file => fs.existsSync(file));
  assert.ok(files.length > 0);
  const used = new Set(files.flatMap(file => [...fs.readFileSync(file, 'utf8')].filter(character => character.codePointAt(0) > 127)));
  for (const character of used) assert.ok(symbols[character], `${character} U+${character.codePointAt(0).toString(16).toUpperCase()}`);
  for (const notation of ['⁻¹', '×ˢ']) assert.ok(symbols[notation], notation);
  assert.equal(unicode.alpha, 'α');
});

test('subscript and superscript letters and signs expand as soon as they are typed', () => {
  assert.deepEqual(expansion('x\\_i'), { start: 1, length: 3, symbol: 'ᵢ' });
  assert.deepEqual(expansion('a\\^2'), { start: 1, length: 3, symbol: '²' });
  assert.deepEqual(expansion('f\\^-'), { start: 1, length: 3, symbol: '⁻' });
});

test('every palette symbol has a description and a Unicode name, and no abbreviation types two symbols', () => {
  const { symbols, categories } = require('../mathematical-symbols');
  const typed = new Map();
  for (const [symbol, { name, unicode: named, abbreviations }] of Object.entries(symbols)) {
    assert.ok(name && named, symbol);
    for (const abbreviation of abbreviations) {
      assert.match(abbreviation, /^([A-Za-z]+|[_^][0-9A-Za-z+=()-])$/, abbreviation);
      assert.ok(!typed.has(abbreviation), abbreviation);
      typed.set(abbreviation, symbol);
      assert.equal(unicode[abbreviation], symbol);
    }
  }
  const placed = new Set();
  for (const { category, sections, symbols: members } of categories) {
    assert.ok(sections.length && members.length, category);
    for (const { section, symbols: listed } of sections) {
      assert.equal(new Set(listed).size, listed.length, `${category} › ${section}`);
      for (const symbol of listed) { assert.ok(symbol, `${category} › ${section}`); placed.add(symbol.symbol); }
    }
  }
  assert.equal(placed.size, Object.keys(symbols).length);
  assert.ok(placed.size > 2500);
  for (const [name, symbol] of [['bbR', 'ℝ'], ['calA', '𝒜'], ['frakp', '𝔭'], ['bfv', '𝐯'], ['subsetneq', '⊊'], ['hookrightarrow', '↪'],
                                ['BbbR', 'ℝ'], ['mscrA', '𝒜'], ['leqslant', '⩽'], ['^A', 'ᴬ'], ['nor', '⊽']]) {
    assert.equal(unicode[name], symbol, name);
  }
});
