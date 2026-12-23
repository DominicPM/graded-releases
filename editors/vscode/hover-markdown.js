'use strict';

/**
 * The server writes mathematics and references to declarations in hover
 * Markdown as images and links with URIs of its own (see docs/editor-protocol.md):
 * `![TeX](graded-math:inline,TEX)`, `![TeX](graded-math:display,TEX)` and
 * `[text](graded:KIND/NAME)`, percent-encoded. Only these exact forms are
 * rewritten, so text that merely contains a dollar sign never is.
 */

const encoded = '[A-Za-z0-9%._~-]';
const mathsMarker = new RegExp(String.raw`!\[((?:\\.|[^\\\]])*)\]\(graded-math:(inline|display),(${encoded}*)\)`, 'g');
const linkMarker = new RegExp(String.raw`\]\(graded:([a-z]+)\/(${encoded}+)\)`, 'g');

/** A code span that shows `text` exactly, whatever backticks it contains. */
function code(text) {
  const longest = Math.max(0, ...(text.match(/`+/g) || []).map(run => run.length));
  const fence = '`'.repeat(longest + 1);
  const pad = text.startsWith('`') || text.endsWith('`') ? ' ' : '';
  return `${fence}${pad}${text}${pad}${fence}`;
}

function decode(text) {
  try { return decodeURIComponent(text); } catch { return undefined; }
}

/** The longest alternative text kept for a formula, in characters; a longer one ends in an ellipsis. */
const longestAlternative = 300;

/**
 * The alternative text of a typeset formula: its source, which a screen
 * reader or a Markdown renderer that shows no images can still read, in
 * place of the picture. Brackets and backslashes are escaped so that the
 * text cannot end the image early.
 */
function alternative(source, display) {
  const flat = source.replace(/\s+/g, ' ').trim();
  const shown = flat.length > longestAlternative ? `${[...flat].slice(0, longestAlternative - 1).join('')}…` : flat;
  return `${display ? 'display' : 'inline'} mathematics: ${shown.replace(/[\\[\]]/g, '\\$&')}`;
}

/**
 * Rewrite the markers in `value`: `maths(tex, display)` gives, or promises,
 * an image URI, or `null` to show the TeX as code instead; `link(kind,
 * name)` gives the link's target. An image keeps the formula's source as its
 * alternative text.
 */
async function rewrite(value, { maths, link }) {
  const typeset = new Map();
  for (const [, , mode, tex] of value.matchAll(mathsMarker)) {
    const source = decode(tex);
    const key = `${mode},${tex}`;
    if (source !== undefined && !typeset.has(key)) typeset.set(key, Promise.resolve(maths(source, mode === 'display')));
  }
  const images = new Map(await Promise.all([...typeset].map(async ([key, uri]) => [key, await uri])));
  return value
    .replace(mathsMarker, (marker, _alt, mode, tex) => {
      const source = decode(tex);
      if (source === undefined) return marker;
      const uri = images.get(`${mode},${tex}`);
      return uri ? `![${alternative(source, mode === 'display')}](${uri})` : code(source);
    })
    .replace(linkMarker, (marker, kind, name) => {
      const decoded = decode(name);
      return decoded === undefined ? marker : `](${link(kind, decoded)})`;
    });
}

/**
 * A declaration's hover Markdown taken apart for a view's tooltip: its
 * signature, the Graded source in the leading fence, and the documentation
 * after the rule. The signature is described by what it says of the
 * declaration [name] of [kind]: a constant's type, a fact's statements with
 * their grades, a notation's source, any other lines as printed, and an
 * alias's expansion. The kind and name themselves are the view's to show.
 */
function declaration(value, kind, name) {
  const parts = /^(`{3,})graded\n([\s\S]*?)\n\1(?:\n+(?:---\n+)?([\s\S]*))?$/.exec(value);
  if (!parts) return { documentation: value };
  let text = parts[2];
  const signature = {};
  const expands = text.indexOf('\n// Expands to ');
  if (expands >= 0) { signature.expansion = text.slice(expands + '\n// Expands to '.length); text = text.slice(0, expands); }
  const typed = /^(\S+) : ([\s\S]+)$/.exec(text);
  const keyword = new RegExp(`^(\\w+) ${name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}(:\\n|$)`).exec(text);
  if (kind === 'constant' && typed?.[1] === name) signature.type = typed[2];
  else if (kind === 'fact') {
    if (keyword) signature.keyword = keyword[1];
    const body = keyword ? text.slice(keyword[0].length).replace(/^ {2}/gm, '') : text;
    signature.statements = body.split('\n').map(line => {
      const graded = /^(.*?) {2}\[([^\]]+)\]$/.exec(line);
      return graded ? { text: graded[1], grade: graded[2] } : { text: line };
    });
  } else if (kind === 'notation') signature.source = text;
  else if (keyword && !keyword[2]) signature.keyword = keyword[1];
  else signature.lines = text.split('\n');
  return { signature, documentation: parts[3] ?? '' };
}

module.exports = { rewrite, code, declaration };
