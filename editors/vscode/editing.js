'use strict';

const { symbols } = require('./mathematical-symbols');
const grammar = require('./graded.tmLanguage.json');

/** Unicode input by LaTeX-like abbreviations: `\alpha` followed by any
 * character that is not a letter becomes `α`, and a subscript or superscript
 * such as `\_1` or `\^n` becomes `₁` or `ⁿ` as soon as its character is
 * typed, since nothing longer begins with it. Completion offers every
 * abbreviation after a backslash. Both are ordinary editor edits: they use
 * the undo stack and never rewrite a whole document. The abbreviations are
 * those of the Symbols view's palette. */
const unicode = Object.freeze(Object.fromEntries(Object.values(symbols).flatMap(({ symbol, abbreviations }) =>
  abbreviations.map(name => [name, symbol]))));

/** The abbreviation that the text before the cursor has just completed: a
 * backslash and a name in the table, followed by the one character typed,
 * which is not a letter, or a subscript's or superscript's `\_` or `\^` and
 * the character just typed. Returns where the abbreviation starts, its length
 * without any terminator, and the symbol, or null. */
function expansion(before) {
  const script = /\\([_^][0-9A-Za-z+=()-])$/.exec(before);
  if (script && Object.prototype.hasOwnProperty.call(unicode, script[1])) return { start: script.index, length: 3, symbol: unicode[script[1]] };
  const match = /\\([A-Za-z]+)[^A-Za-z]$/.exec(before);
  if (!match || !Object.prototype.hasOwnProperty.call(unicode, match[1])) return null;
  return { start: match.index, length: match[1].length + 1, symbol: unicode[match[1]] };
}

/** The text of the `///` documentation block up to `character` on `line`,
 * where `text(i)` is line `i`; null when the position is not in documentation. */
function documentationBefore(text, line, character) {
  const documentation = /^\s*\/\/\/(?!\/) ?/;
  const opening = documentation.exec(text(line));
  if (!opening || character < opening[0].length) return null;
  const lines = [text(line).slice(opening[0].length, character)];
  for (let previous = line - 1; previous >= 0; previous--) {
    const prefix = documentation.exec(text(previous));
    if (!prefix) break;
    lines.unshift(text(previous).slice(prefix[0].length));
  }
  return lines.join('\n');
}

/** Whether documentation text ends inside another language than Graded's:
 * in an unclosed fenced block other than a Graded one, such as a `tikz`
 * figure, or in an unclosed `$…$` or `$$…$$` outside code spans and fenced
 * blocks. Abbreviations are left alone there, since names such as `\hat`,
 * `\sqrt` and `\in` are TeX's own commands. A fence without a language
 * holds Graded source, as a code span does. */
function insideOtherLanguage(documentation) {
  const prose = [];
  let fence = null;
  for (const line of documentation.split('\n')) {
    const marker = /^\s*(`{3,}|~{3,})\s*([^\s`]*)/.exec(line);
    if (fence === null) {
      if (marker) fence = { marker: marker[1], language: marker[2] };
      else prose.push(line);
    } else if (marker && marker[2] === '' && marker[1][0] === fence.marker[0] && marker[1].length >= fence.marker.length) {
      fence = null;
    }
  }
  if (fence !== null) return fence.language !== '' && fence.language !== 'graded';
  const text = prose.join('\n').replace(/\\[\\$`]/g, '').replace(/(`+)[\s\S]*?\1(?!`)/g, '');
  if (text.includes('`')) return false;
  let open = null;
  for (const delimiter of text.match(/\$\$|\$/g) || []) {
    if (open === null) open = delimiter;
    else if (open === delimiter) open = null;
  }
  return open !== null;
}

/** The text of a `section`, `subsection` or `subsubsection` heading on
 * `text` up to `character`, whose title may hold TeX such as `$E_2$`; null
 * when the position is not in a heading's title. */
function headingBefore(text, character) {
  const heading = /^\s*(?:sub)*section\s+/.exec(text);
  return heading && character >= heading[0].length ? text.slice(heading[0].length, character) : null;
}

/** Whether `position` of `document` lies in TeX or another language in its
 * documentation or a heading's title. */
function inOtherLanguage(document, position) {
  const text = documentationBefore(line => document.lineAt(line).text, position.line, position.character)
    ?? headingBefore(document.lineAt(position.line).text, position.character);
  return text !== null && insideOtherLanguage(text);
}

/** Whether a line beginning a declaration, as the grammar ends an `ML` block at one. */
const declaration = new RegExp(`^\\s*${grammar.repository.mlDeclaration.end}`, 'u');

/** Whether `line` of `document` lies in an `ML` block, which holds OCaml. */
function inML(document, line) {
  for (let previous = line; previous >= 0; previous--) {
    const text = document.lineAt(previous).text;
    if (declaration.test(text)) return /^\s*ML\b/.test(text);
  }
  return false;
}

/** How the text before a place on a line stands with respect to a string
 * literal: whether it ends [inside] one, and whether its last character
 * there is a backslash that [escape]s what follows. */
function stringBefore(prefix) {
  let inside = false, escape = false;
  for (let index = 0; index < prefix.length; index++) {
    const character = prefix[index];
    if (!inside) {
      if (character === '/' && prefix[index + 1] === '/') return { inside: false, escape: false };
      inside = character === '"';
    } else if (escape) escape = false;
    else if (character === '\\') escape = true;
    else if (character === '"') inside = false;
  }
  return { inside, escape };
}

/** Whether an abbreviation may stand at `character` of `line`: not in TeX or another language,
 * in OCaml, or where a backslash is already an escape's. */
function mayAbbreviate(document, line, character) {
  return !stringBefore(document.lineAt(line).text.slice(0, character)).escape
    && !inOtherLanguage(document, { line, character }) && !inML(document, line);
}

/** Whether a change's text is what typing inserts: nothing, as a deletion
 * does, one character, an auto-closed pair such as `()`, or a line break
 * with the indentation and documentation prefix that Enter adds. */
const typed = text => text === '' || [...text].length === 1 || /^(?:\(\)|\{\}|"")$/.test(text)
  || /^\r?\n[ \t]*(?:\/\/\/ )?$/.test(text);

/** The abbreviations that a typing event in `document`, after its
 * `changes`, has just completed, one for each cursor: the line, start and
 * length of each and its symbol. A change made by anything but typing,
 * such as a paste, leaves the whole event alone. Change ranges are those of
 * the text before the event, so each insertion is found in the text after
 * it by its offset, shifted by the changes before it. */
function typedExpansions(document, changes) {
  if (!changes.every(change => typed(change.text))) return [];
  const found = [];
  for (const change of changes) {
    if (change.text === '') continue;
    const offset = change.rangeOffset + changes.filter(other => other.rangeOffset < change.rangeOffset)
      .reduce((shift, other) => shift + other.text.length - other.rangeLength, 0);
    const at = document.positionAt(offset);
    const expanded = expansion(document.lineAt(at.line).text.slice(0, at.character) + change.text[0]);
    if (!expanded || !mayAbbreviate(document, at.line, expanded.start)) continue;
    // In a string, `\n` and `\t` are escapes, so a name beginning with one is only
    // ever expanded by choosing it from the completions.
    const text = document.lineAt(at.line).text;
    if (stringBefore(text.slice(0, expanded.start)).inside && /[nt]/.test(text[expanded.start + 1])) continue;
    found.push({ line: at.line, ...expanded });
  }
  return found;
}

function registerEditing(vscode) {
  // The setting is read for each workspace folder, and read again only when
  // it changes, not on every keystroke.
  const enabled = new Map();
  const abbreviating = document => {
    const key = vscode.workspace.getWorkspaceFolder(document.uri)?.uri.toString() ?? '';
    if (!enabled.has(key)) enabled.set(key, vscode.workspace.getConfiguration('graded', document.uri).get('abbreviations', true));
    return enabled.get(key);
  };
  const configuration = vscode.workspace.onDidChangeConfiguration(event => {
    if (event.affectsConfiguration('graded.abbreviations')) enabled.clear();
  });
  const completion = vscode.languages.registerCompletionItemProvider({ language: 'graded', scheme: 'file' }, {
    provideCompletionItems(document, position) {
      const prefix = document.lineAt(position.line).text.slice(0, position.character);
      const match = /\\([A-Za-z]*|[_^][0-9A-Za-z+=()-]?)$/.exec(prefix);
      if (!match || !mayAbbreviate(document, position.line, match.index)) return [];
      return Object.entries(unicode).filter(([name]) => name.startsWith(match[1])).map(([name, value]) => {
        const item = new vscode.CompletionItem(`\\${name}  ${value}`, vscode.CompletionItemKind.Text);
        item.insertText = value;
        item.filterText = `\\${name}`;
        item.range = new vscode.Range(position.line, position.character - match[0].length, position.line, position.character);
        item.detail = `Insert ${value}`;
        return item;
      });
    }
  }, '\\');
  // Expand what is typed at every cursor of the editor that typed it, and
  // leave pasting, undoing, redoing and other programs' edits alone.
  const typing = vscode.workspace.onDidChangeTextDocument(event => {
    if (event.document.languageId !== 'graded' || event.reason !== undefined || !abbreviating(event.document)) return;
    const editor = vscode.window.activeTextEditor;
    if (!editor || editor.document !== event.document) return;
    const found = typedExpansions(event.document, event.contentChanges);
    if (!found.length) return;
    const source = ({ line, start, length }) => event.document.lineAt(line).text.slice(start, start + length);
    const expected = found.map(source);
    // VS Code refuses an edit when more text has arrived, as in fast typing;
    // it is made again while what it replaces is still there. The expansion
    // is its own undo step, so that undoing it gives back the abbreviation
    // as typed, as in other editors with abbreviations.
    const expand = remaining => Promise.resolve(editor.edit(builder => {
      for (const { line, start, length, symbol } of found) builder.replace(new vscode.Range(line, start, line, start + length), symbol);
    }, { undoStopBefore: true, undoStopAfter: false })).then(done => {
      if (done === false && remaining > 0 && found.every((each, index) => source(each) === expected[index])) return expand(remaining - 1);
      return undefined;
    });
    // An editor closed meanwhile has nothing left to expand.
    expand(5).catch(() => {});
  });
  return [completion, typing, configuration];
}

module.exports = { registerEditing, unicode, expansion, typedExpansions, documentationBefore, headingBefore, insideOtherLanguage };
