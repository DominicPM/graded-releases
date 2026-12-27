'use strict';

// Run the shipped script on pages with and without Mermaid diagrams, in a
// small DOM: a page with diagrams loads the Mermaid the site carries through
// an ordinary script element and draws each with it in the page's colours,
// naming each drawing by its description and leaving any diagram it cannot
// draw, or all of them if Mermaid cannot be loaded, marked undrawn and
// reported; a page without diagrams loads nothing.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');

const script = fs.readFileSync(process.argv[2], 'utf8');
const settle = () => new Promise(resolve => setImmediate(resolve));

const classes = () => {
  const names = new Set();
  return {
    names,
    add(name) { names.add(name); },
    remove(name) { names.delete(name); },
    contains(name) { return names.has(name); },
    toggle(name, force) { if (force ?? !names.has(name)) names.add(name); else names.delete(name); },
  };
};

// An element with attributes.
const element = () => ({
  attributes: new Map(),
  setAttribute(key, value) { this.attributes.set(key, String(value)); },
  removeAttribute(key) { this.attributes.delete(key); },
});

// A diagram, with its caption, whose drawing Mermaid leaves an SVG in, or not.
const diagram = source => {
  const caption = element();
  return {
    ...element(), textContent: source, classList: classes(), dataset: { alt: `Described: ${source}` }, svg: null,
    caption, parentElement: { querySelector(selector) { return selector === 'figcaption' ? caption : null; } },
    querySelector(selector) { return selector === 'svg' ? this.svg : null; },
  };
};

// Load the script on a page with these diagrams, returning the scripts the
// page appended.
const page = diagrams => {
  const appended = [], reported = [];
  const document = {
    activeElement: null,
    documentElement: { dataset: {}, classList: classes() },
    body: { dataset: {}, classList: classes(), appendChild(element) { element.isConnected = true; } },
    fonts: { ready: Promise.resolve() },
    addEventListener() {},
    getElementById() { return null; },
    querySelector() { return null; },
    querySelectorAll(selector) { return selector === 'pre.mermaid' ? diagrams : []; },
    createElement(name) {
      if (name === 'script') return {};
      if (name === 'span') return { style: {}, isConnected: false };
      throw new Error(`Unexpected element: ${name}`);
    },
    head: { appendChild(element) { appended.push(element); } },
  };
  const window = { innerWidth: 800, innerHeight: 600, addEventListener() {} };
  vm.runInNewContext(script, {
    document, window, localStorage: { getItem() { return null; } },
    location: { hash: '' }, matchMedia() { return { matches: false, addEventListener() {} }; },
    getComputedStyle: probe => ({ color: `resolved ${probe.style.color}` }),
    console: { error(...message) { reported.push(message); } },
    TextEncoder, setTimeout, clearTimeout, queueMicrotask,
  });
  return { appended, reported, window };
};

// A Mermaid that draws the diagrams whose source says so, and fails on the
// rest.
const mermaid = () => ({
  options: null, nodes: [],
  initialize(options) { this.options = options; },
  run({ nodes }) {
    this.nodes.push(...nodes);
    for (const node of nodes) {
      if (!node.textContent.includes('draws')) return Promise.reject(new Error('Parse error'));
      node.svg = { ...element(), attributes: new Map([['aria-roledescription', 'flowchart-v2']]) };
    }
    return Promise.resolve();
  },
});

(async () => {
  const drawable = diagram('graph LR; draws --> fine'), broken = diagram('graph LR; broken');
  const { appended, reported, window } = page([drawable, broken]);
  assert.equal(appended.length, 1, 'a page with diagrams appends one script');
  assert.equal(appended[0].src, 'assets/mermaid/mermaid.min.js', 'Mermaid is the copy the site carries');
  window.mermaid = mermaid();
  appended[0].onload();
  await settle();
  assert.equal(window.mermaid.options.securityLevel, 'strict');
  assert.equal(window.mermaid.options.startOnLoad, false);
  assert.equal(window.mermaid.options.theme, 'base', 'diagrams are drawn in the page\'s own colours');
  assert.equal(window.mermaid.options.themeVariables.primaryTextColor, 'resolved var(--ink)');
  // The page's array belongs to the script's realm, so its elements are compared.
  assert.deepEqual([...window.mermaid.nodes], [drawable, broken], 'every diagram is drawn, one at a time');
  assert.equal(drawable.classList.contains('undrawn'), false, 'a drawn diagram is not marked');
  assert.deepEqual([...drawable.svg.attributes], [['role', 'img'], ['aria-label', 'Described: graph LR; draws --> fine']],
    'a drawing is an image named by its description');
  assert.equal(drawable.caption.attributes.has('aria-hidden'), false,
    'a drawn diagram\'s caption, which may hold links and mathematics, stays readable');
  assert.equal(broken.classList.contains('undrawn'), true, 'a diagram Mermaid cannot draw is marked undrawn');
  assert.equal(broken.caption.attributes.has('aria-hidden'), false, 'an undrawn diagram keeps its caption');
  assert.equal(reported.length, 1, 'a diagram Mermaid cannot draw is reported');

  const unloaded = [diagram('graph LR; draws'), diagram('graph LR; draws too')];
  const missing = page(unloaded);
  missing.appended[0].onerror(new Error('not found'));
  await settle();
  assert.deepEqual(unloaded.map(element => element.classList.contains('undrawn')), [true, true],
    'every diagram stays in view, marked undrawn, when Mermaid cannot be loaded');

  assert.equal(page([]).appended.length, 0, 'a page without diagrams loads no Mermaid');
})().catch(error => { console.error(error); process.exitCode = 1; });
