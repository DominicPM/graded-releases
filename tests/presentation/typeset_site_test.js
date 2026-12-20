'use strict';

// The stage that turns a generated site's TeX placeholders into pictures.
const { requireMathJax } = require('./site_test_support.cjs');
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');

requireMathJax();
const repo = path.resolve(__dirname, '../..');
const script = path.join(repo, 'src/presentation/typeset-site.js');
const editor = path.join(repo, 'editors/vscode');

test('site typesetting rejects active TeX and leaves escaped source as code', () => {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-typeset-'));
  try {
    const file = path.join(directory, 'index.html');
    fs.writeFileSync(file, String.raw`<span class="tex">\href{javascript:alert(1)}{x}</span><span class="tex">x^2</span>`);
    const run = spawnSync(process.execPath, [script, directory, '--jobs', '2', '--no-cache'], { encoding: 'utf8' });
    assert.equal(run.status, 1, run.stderr);
    const html = fs.readFileSync(file, 'utf8');
    assert.match(html, /<code class="tex-error">/);
    assert.match(html, /<svg /);
    assert.doesNotMatch(html, /(?:href|style)="[^"]*javascript:/);
    assert.match(run.stderr, /1 rejected/);
    assert.match(run.stderr, /on 2 workers/);
  } finally {
    fs.rmSync(directory, { recursive: true, force: true });
  }
});

test('site typesetting reports scan, in-run reuse, conversion, writes and no-op counts', () => {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-typeset-progress-'));
  try {
    const formula = '<span class="tex">x^2</span>';
    fs.writeFileSync(path.join(directory, 'index.html'), formula + formula);
    fs.writeFileSync(path.join(directory, 'other.html'), formula);
    const run = () => spawnSync(process.execPath, [script, directory, '--jobs', '1', '--no-cache'],
      { encoding: 'utf8' });
    const first = run();
    assert.equal(first.status, 0, first.stderr);
    assert.match(first.stderr, /scanned 2 pages and 3 pending formula occurrences in [0-9.]+ s; 1 distinct, 2 in-run reuse hits/);
    assert.match(first.stderr, /typesetting 1 distinct formulas on 1 workers/);
    assert.match(first.stderr, /typesetting finished in [0-9.]+ s/);
    assert.match(first.stderr, /wrote 2 pages, 0 unchanged from 2 pages in [0-9.]+ s/);
    assert.match(first.stderr, /in [0-9.]+ s total/);
    const second = run();
    assert.equal(second.status, 0, second.stderr);
    assert.match(second.stderr, /scanned 2 pages and 0 pending formula occurrences/);
    assert.match(second.stderr, /on 0 workers/);
    assert.match(second.stderr, /wrote 0 pages, 2 unchanged/);
  } finally {
    fs.rmSync(directory, { recursive: true, force: true });
  }
});

test('site typesetting streams several formula batches deterministically and removes its result spool', () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-typeset-batches-'));
  try {
    const serial = path.join(root, 'serial');
    const parallel = path.join(root, 'parallel');
    fs.mkdirSync(serial);
    fs.mkdirSync(parallel);
    const formulas = Array.from({ length: 70 }, (_, index) => `<span class="tex">x_{${index}}</span>`).join('\n');
    fs.writeFileSync(path.join(serial, 'index.html'), formulas);
    fs.writeFileSync(path.join(parallel, 'index.html'), formulas);
    const serialRun = spawnSync(process.execPath, [script, serial, '--jobs', '1', '--no-cache'],
      { encoding: 'utf8' });
    assert.equal(serialRun.status, 0, serialRun.stderr);
    const run = spawnSync(process.execPath, [script, parallel, '--jobs', '2', '--no-cache'],
      { encoding: 'utf8' });
    assert.equal(run.status, 0, run.stderr);
    assert.match(run.stderr, /typesetting 70 distinct formulas on 2 workers/);
    const html = fs.readFileSync(path.join(parallel, 'index.html'), 'utf8');
    assert.equal(html.match(/<span class="math">/g).length, 70);
    assert.equal(html, fs.readFileSync(path.join(serial, 'index.html'), 'utf8'));
    assert.equal(fs.readdirSync(root).filter(name => name.startsWith('.graded-typeset-results-')).length, 0,
      'the private formula-result spool is removed');
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});

test('site typesetting removes the spools of dead runs and leaves those of live ones', () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-typeset-spools-'));
  try {
    const site = path.join(root, 'site');
    fs.mkdirSync(site);
    fs.writeFileSync(path.join(site, 'index.html'), '<span class="tex">x</span>');
    const dead = spawnSync(process.execPath, ['-e', ''], { encoding: 'utf8' }).pid;
    const spool = (name, owner) => {
      const directory = path.join(root, `.graded-typeset-results-${name}`);
      fs.mkdirSync(directory, { mode: 0o700 });
      if (owner !== undefined) fs.writeFileSync(path.join(directory, 'owner'), String(owner));
      return directory;
    };
    const abandoned = spool('dead', dead), live = spool('live', process.pid), starting = spool('starting');
    const run = spawnSync(process.execPath, [script, site, '--jobs', '1', '--no-cache'],
      { encoding: 'utf8' });
    assert.equal(run.status, 0, run.stderr);
    assert.equal(fs.existsSync(abandoned), false);
    assert.equal(fs.existsSync(live), true);
    assert.equal(fs.existsSync(starting), true);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});

test('site typesetting forgets formulas unused for a month, keeps those it reads, and keeps within its size', () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-typeset-retention-'));
  try {
    const site = path.join(root, 'site'), cache = path.join(root, 'cache'), page = path.join(site, 'index.html');
    fs.mkdirSync(site);
    const run = (raw, ...options) => {
      fs.writeFileSync(page, raw);
      const result = spawnSync(process.execPath, [script, site, '--jobs', '1', '--cache', cache, ...options],
        { encoding: 'utf8' });
      assert.equal(result.status, 0, result.stderr);
    };
    run('<span class="tex">x</span>');
    const [entry] = fs.readdirSync(cache).map(name => path.join(cache, name));
    const stale = path.join(cache, 'stale.json');
    fs.writeFileSync(stale, '{}', { mode: 0o600 });
    const old = new Date(Date.now() - 60 * 24 * 60 * 60 * 1000);
    for (const file of [entry, stale]) fs.utimesSync(file, old, old);
    run('<span class="tex">x</span>');
    assert.equal(fs.existsSync(stale), false);
    assert.ok(fs.statSync(entry).mtimeMs > old.getTime() + 24 * 60 * 60 * 1000);
    // Beyond the limit, the least recently read go first: here, everything.
    run('<span class="tex">y</span>');
    assert.equal(fs.readdirSync(cache).length, 2);
    run('<span class="tex">z</span>', '--cache-limit', '0');
    assert.equal(fs.readdirSync(cache).length, 0);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});

test('site typesetting reuses each cached formula and refuses stale or invalid entries', () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-typeset-cache-'));
  try {
    const site = path.join(root, 'site'), cache = path.join(root, 'cache');
    fs.mkdirSync(site);
    // The cache's identity is read from wherever the scripts are, so each change below is to a private copy.
    const copies = path.join(root, 'editors/vscode'), scriptCopy = path.join(root, 'src/presentation/typeset-site.js');
    fs.mkdirSync(copies, { recursive: true });
    fs.mkdirSync(path.dirname(scriptCopy), { recursive: true });
    fs.writeFileSync(scriptCopy, fs.readFileSync(script));
    for (const name of ['maths.js', 'package-lock.json']) fs.copyFileSync(path.join(editor, name), path.join(copies, name));
    const file = path.join(site, 'index.html');
    const raw = '<span class="tex">x^2</span>';
    const run = (text, store = cache) => {
      fs.writeFileSync(file, text);
      return spawnSync(process.execPath, [scriptCopy, site, '--jobs', '1', '--cache', store], { encoding: 'utf8' });
    };
    const first = run(raw);
    assert.equal(first.status, 0, first.stderr);
    assert.match(first.stderr, /restored 0 formulas/);
    const [firstEntry] = fs.readdirSync(cache).map(name => path.join(cache, name));
    const final = fs.readFileSync(file, 'utf8');
    assert.match(final, /<svg /);
    const hit = run(raw);
    assert.equal(hit.status, 0, hit.stderr);
    assert.match(hit.stderr, /restored 1 formulas from the persistent formula cache/);
    assert.match(hit.stderr, /typesetting 0 distinct formulas on 0 workers/);
    assert.equal(fs.readFileSync(file, 'utf8'), final, 'a restored formula is drawn as when it was typeset');
    // An edited page typesets only the formulas it did not have.
    const edited = run(raw + '<div class="tex display">x^3</div>' + raw);
    assert.equal(edited.status, 0, edited.stderr);
    assert.match(edited.stderr, /restored 1 formulas/);
    assert.match(edited.stderr, /typesetting 1 distinct formulas on 1 workers/);
    assert.equal(fs.readdirSync(cache).length, 2);
    const entries = fs.readdirSync(cache).length;
    const damage = (change) => {
      const json = JSON.parse(fs.readFileSync(firstEntry, 'utf8'));
      change(json);
      fs.writeFileSync(firstEntry, JSON.stringify(json));
      const result = run(raw);
      assert.equal(result.status, 0, result.stderr);
      assert.match(result.stderr, /restored 0 formulas/);
      assert.equal(fs.readFileSync(file, 'utf8'), final, 'a refused entry is typeset again and rewritten');
    };
    damage(json => { json.svg = json.svg.replace('<svg', '<svg data-planted="1"'); });
    damage(json => { json.schema = 999; });
    damage(json => { json.key = 'another formula'; });
    fs.appendFileSync(scriptCopy, '\n// A different processor revision.\n');
    const revision = run(raw);
    assert.equal(revision.status, 0, revision.stderr);
    assert.match(revision.stderr, /restored 0 formulas/);
    const before = fs.readdirSync(cache).length;
    for (let attempt = 0; attempt < 2; attempt++) {
      const rejected = run(String.raw`<span class="tex">\undefinedmacro</span>`);
      assert.equal(rejected.status, 1, rejected.stderr);
      assert.equal(fs.readdirSync(cache).length, before, 'rejected TeX is never cached');
    }
    assert.ok(entries <= before);
    assert.ok(fs.readdirSync(cache).every(name => name.endsWith('.json')));
    const inside = path.join(site, 'cache'), refused = run(raw, inside);
    assert.equal(refused.status, 0, refused.stderr);
    assert.match(refused.stderr, /formula cache disabled: cache must be outside the generated site/);
    assert.ok(!fs.existsSync(inside));
  } finally { fs.rmSync(root, { recursive: true, force: true }); }
});

test('site typesetting defines glyphs beside MathML and preserves all parts of a card asset', () => {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-typeset-glyphs-'));
  try {
    const page = path.join(directory, 'index.html');
    const first = 'assets/cards/A.js', second = 'assets/parts/2/cards/A.js';
    const shard = path.join(directory, first), continuation = path.join(directory, second);
    fs.writeFileSync(page, '<html><body data-page="index.html">\n<span class="tex">x^2</span> and <span class="tex">x + 2</span></body></html>');
    fs.mkdirSync(path.dirname(shard), { recursive: true });
    fs.mkdirSync(path.dirname(continuation), { recursive: true });
    const cardScript = (key, formula) => 'window.gradedCards=window.gradedCards||new Map();for(const [key,html] of '
      + JSON.stringify([[key, `<div class="card"><span class="tex">${formula}</span></div>`]])
      + ')window.gradedCards.set(key,html);\n';
    fs.writeFileSync(shard, cardScript('fact:A.b', 'y \\le x')
      + `(window.gradedParts||=new Map()).set(${JSON.stringify(first)},${JSON.stringify([second])});\n`);
    fs.writeFileSync(continuation, cardScript('fact:A.c', 'x^3'));
    const run = spawnSync(process.execPath, [script, directory, '--jobs', '2', '--no-cache'], { encoding: 'utf8' });
    assert.equal(run.status, 0, run.stderr);
    const html = fs.readFileSync(page, 'utf8');
    const ids = [...html.matchAll(/ id="([^"]+)"/g)].map(match => match[1]);
    assert.equal(new Set(ids).size, ids.length, 'every id on the page is unique');
    assert.equal(html.match(/<defs>/g).length, 1, 'one sheet of glyphs');
    assert.match(html, /<body data-page="index.html">\n<svg id="graded-glyphs"/);
    assert.equal(html.match(/<path id="glyph-NCM-I-1D465" d="/g).length, 1, 'x is defined once');
    assert.equal(html.match(/href="#glyph-NCM-I-1D465"/g).length, 2, 'and drawn twice');
    assert.match(html, /<span class="math"><svg [^>]*aria-hidden="true"[^>]*>.*?<\/svg><math><msup><mi>x<\/mi><mn>2<\/mn><\/msup><\/math><\/span>/);
    assert.doesNotMatch(html, /data-latex|data-mml-node|MJX-/);
    // A drawing is written briefly: the parser supplies its namespace, the
    // stylesheet its colour, and a glyph is placed by its own coordinates.
    assert.doesNotMatch(html, /<span class="math"><svg [^>]*xmlns=|focusable="false"><g|<g>|stroke="currentColor"|<\/use>/);
    assert.match(html, /<span class="math"><svg [^>]*><g transform="scale\(1,-1\)"><use href="#glyph-NCM-I-1D465"\/><use href="#glyph-NCM-N-2B" x="[0-9.]+"\/>/);
    const cards = new Map(), glyphs = [];
    const window = { gradedCards: cards, gradedGlyphs: glyphs };
    new Function('window', fs.readFileSync(shard, 'utf8'))(window);
    assert.match(cards.get('fact:A.b'), /<span class="math"><svg .*href="#glyph-NCM-N-2264"/);
    assert.match(glyphs.join(''), /<path id="glyph-NCM-N-2264" d="/);
    assert.deepEqual(window.gradedParts.get(first), [second]);
    new Function('window', fs.readFileSync(continuation, 'utf8'))(window);
    assert.match(cards.get('fact:A.c'), /<math><msup><mi>x<\/mi><mn>3<\/mn><\/msup><\/math>/);
  } finally {
    fs.rmSync(directory, { recursive: true, force: true });
  }
});
