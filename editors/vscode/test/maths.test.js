'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');
const { render, typeset } = require('../maths');

const svg = uri => Buffer.from(uri.slice(uri.indexOf(',') + 1), 'base64').toString('utf8');

test('TeX becomes an SVG image drawn in the requested colour and size', () => {
  const uri = render('x^2 + \\frac{a}{b}', false, '#123456', 8);
  assert.match(uri, /^data:image\/svg\+xml;base64,/);
  const drawing = svg(uri);
  assert.match(drawing, /^<svg /);
  assert.ok(drawing.includes('#123456'));
  assert.ok(!drawing.includes('currentColor'));
  assert.match(drawing, /width="[0-9.]+px"/);
  assert.doesNotMatch(drawing, /width="[0-9.]+ex"/);
});

test('display mathematics is typeset in display style', () => {
  assert.notEqual(render('\\sum_i x_i', true, '#000000', 8), render('\\sum_i x_i', false, '#000000', 8));
});

test('ordinary juxtaposition in documented mathematics is typeset', () => {
  assert.match(render('a k + a l = a (k + l)', false, '#000000', 8), /^data:image\/svg\+xml;base64,/);
});

test('the documented TeX extensions remain available after the MathJax upgrade', () => {
  for (const tex of [String.raw`\cancel{x}`, String.raw`\begin{cases}x&x>0\\0&x=0\end{cases}`,
    String.raw`\ce{H2O}`, String.raw`\qty{x}`]) {
    assert.match(typeset(tex, false), /^<svg /, tex);
  }
});

test('dynamic New Computer Modern alphabets load during Node typesetting', () => {
  const drawing = typeset(String.raw`\mathbb{R}\;\mathcal{F}\;\mathsf{X}`, false);
  assert.match(drawing, /^<svg /);
  assert.doesNotMatch(drawing, /data-mjx-error/);
});

test('every alphabet the font provides can be loaded', () => {
  typeset('x', false);
  const { mathjax } = require('@mathjax/src/js/mathjax.js');
  const directory = path.join(path.dirname(require.resolve('@mathjax/mathjax-newcm-font/js/svg.js')), 'svg', 'dynamic');
  const files = fs.readdirSync(directory).filter(file => file.endsWith('.js'));
  assert.ok(files.length > 0);
  for (const file of files) assert.doesNotThrow(() => mathjax.asyncLoad(`@mathjax/mathjax-newcm-font/js/svg/dynamic/${file}`), file);
});

test('the bundled extension draws every alphabet and extension without node_modules', () => {
  // The packaged extension has only its bundles, so a module MathJax loads by
  // a computed name would be missing there and its formula shown as code.
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-maths-bundle-'));
  try {
    require('../build').build(directory);
    const bundle = path.join(directory, 'maths-worker.js');
    const formulas = [String.raw`\mathbb{R}`, String.raw`\mathfrak{g}`, String.raw`\mathcal{C}`, String.raw`\mathscr{F}`,
      String.raw`\mathsf{X}`, String.raw`\mathtt{x}`, String.raw`\twoheadrightarrow`, String.raw`\llbracket t\rrbracket`,
      String.raw`\cancel{x}`, String.raw`\begin{cases}x&x>0\\0&x=0\end{cases}`, String.raw`\ce{H2O}`, String.raw`\qty{x}`];
    const run = spawnSync(process.execPath, ['-e',
      `const { typeset } = require(${JSON.stringify(bundle)}); process.stdout.write(JSON.stringify(${JSON.stringify(formulas)}.map(tex => typeset(tex, false))));`],
    { cwd: directory, encoding: 'utf8' });
    assert.equal(run.status, 0, run.stderr);
    assert.equal(run.stderr, '');
    // Each drawing numbers its glyph IDs by how many came before it.
    const glyphs = drawing => drawing.replace(/MJX-\d+-/g, 'MJX-');
    assert.deepEqual(JSON.parse(run.stdout).map(glyphs), formulas.map(tex => glyphs(typeset(tex, false))));
  } finally {
    fs.rmSync(directory, { recursive: true, force: true });
  }
});

test('invalid TeX is refused rather than drawn as an error', () => {
  assert.equal(render('\\frac{', false, '#000000', 8), null);
  assert.equal(render('\\undefinedmacro', false, '#000000', 8), null);
});

test('a repeated formula is served from the cache', () => {
  assert.equal(render('y', false, '#000000', 7), render('y', false, '#000000', 7));
});

test('source TeX cannot set links, styles, classes or IDs', () => {
  for (const tex of [
    String.raw`\href{javascript:alert(1)}{x}`,
    String.raw`\href{https://example.com}{x}`,
    String.raw`\style{position:fixed}{x}`,
    String.raw`\class{arbitrary}{x}`,
    String.raw`\cssId{arbitrary}{x}`,
    String.raw`\require{html}`
  ]) {
    assert.throws(() => typeset(tex, false));
    assert.equal(render(tex, false, '#000000', 8), null);
  }
  assert.match(typeset(String.raw`x + \frac{a}{b}`, false), /^<svg /);
});

test('an inline formula is one picture, never broken before a relation', () => {
  const drawing = typeset(String.raw`0 \le n < n + 1 = m`, false);
  assert.equal(drawing.match(/<svg/g).length, 1);
  assert.doesNotMatch(drawing, /mjx-break/);
});

test('no formula changes how a later one is read', () => {
  for (const tex of [String.raw`\newcommand{\leaked}{Z}\leaked`, String.raw`\def\leaked{Z}`, String.raw`\begingroup x\endgroup`])
    assert.throws(() => typeset(tex, false), tex);
  assert.throws(() => typeset(String.raw`\leaked`, false));
  for (let repeat = 0; repeat < 2; repeat++) assert.match(typeset(String.raw`x \tag{1} \label{one}`, true), /^<svg /);
});
