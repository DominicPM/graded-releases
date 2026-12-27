'use strict';

// Run the shipped script with a small DOM implementing the popup's actual
// focus and keyboard events. Script loading and card resolution remain async.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');

const listeners = new Map(), loaded = [];
let failing = false;
const dispatch = (type, event) => {
  for (const listener of listeners.get(type) || []) listener(event);
};
const classList = { add() {}, remove() {}, contains() { return false; }, toggle() {} };
const document = {
  activeElement: null,
  documentElement: { dataset: {}, classList },
  body: { dataset: {}, classList },
  addEventListener(type, listener) {
    if (!listeners.has(type)) listeners.set(type, []);
    listeners.get(type).push(listener);
  },
  querySelector() { return null; },
  querySelectorAll() { return []; },
  createElement(name) {
    if (name === 'template') return { content: { firstElementChild: { cloneNode() { return card; } } } };
    if (name === 'script') return { remove() {} };
    throw new Error(`Unexpected element: ${name}`);
  },
  head: { appendChild(script) {
    loaded.push(script.src);
    // An asset in parts names them as it runs.
    if (script.src === 'assets/cards/Parted.js')
      (window.gradedParts ||= new Map()).set(script.src, ['assets/parts/2/cards/Parted.js', 'assets/parts/3/cards/Parted.js']);
    queueMicrotask(() => (failing ? script.onerror() : script.onload()));
  } },
};

// Every card has a kind and place, and a summary.
const card = {
  querySelector(selector) {
    return { '.where': { textContent: 'theorem  in Example' }, '.summary': { textContent: '\n The identity.' } }[selector] ?? null;
  },
};
// What the page announces.
const status = { textContent: '' };

// A reference's bare data-e leaves its target to name its card.
const focusable = (reference = false) => ({
  dataset: reference ? { e: '' } : {},
  isConnected: true,
  tagName: 'A',
  attributes: new Map(),
  closest(selector) { return reference && /\[data-e\]/.test(selector) ? this : null; },
  getAttribute(key) { return key === 'href' && reference ? 'Example.html#fact%3AExample.identity' : (this.attributes.get(key) ?? null); },
  setAttribute(key, value) { this.attributes.set(key, value); },
  removeAttribute(key) { this.attributes.delete(key); },
  getBoundingClientRect() { return { left: 10, top: 10, bottom: 30 }; },
  focus() {
    if (document.activeElement === this) return;
    document.activeElement = this;
    dispatch('focusin', { target: this });
  },
});
const anchor = focusable(true), popupLink = focusable(), elsewhere = focusable();
// A reference whose page's cards fail to load.
const unreachable = Object.assign(focusable(true), {
  getAttribute(key) { return key === 'href' ? 'Failing.html#fact%3AFailing.x' : (this.attributes.get(key) ?? null); },
});
// A reference whose page's cards are written in parts.
const parted = Object.assign(focusable(true), {
  getAttribute(key) { return key === 'href' ? 'Parted.html#fact%3AParted.x' : (this.attributes.get(key) ?? null); },
});
// A reference naming its declaration, which an interpretation transported,
// leads to the interpretation.
const transported = Object.assign(focusable(true), {
  dataset: { e: 'fact:Example.Copy.identity' },
  getAttribute(key) { return key === 'href' ? 'Example.html#interpretation%3AExample.Copy' : (this.attributes.get(key) ?? null); },
});
const popup = {
  hidden: true, style: {}, offsetWidth: 200, offsetHeight: 100,
  setAttribute() {}, removeAttribute() {}, replaceChildren() {},
  contains(element) { return element === popupLink; },
  querySelectorAll() { return [popupLink]; },
};
document.getElementById = id => ({ 'graded-popup': popup, 'graded-status': status })[id] ?? null;
const window = {
  innerWidth: 800, innerHeight: 600,
  gradedCards: new Map([['fact:Example.identity', '<div class="card"></div>']]),
  addEventListener() {},
};
const location = { hash: '' };
const run = location => vm.runInNewContext(fs.readFileSync(process.argv[2], 'utf8'), {
  document, window, localStorage: { getItem() { return null; } },
  location, matchMedia() { return { matches: false, addEventListener() {} }; },
  setTimeout, clearTimeout, queueMicrotask,
});
// A fragment that is not valid percent-encoding must not stop the page's script.
assert.doesNotThrow(() => run({ hash: '#100%' }));
listeners.clear();
run(location);

const settle = () => new Promise(resolve => setImmediate(resolve));
const spoken = () => new Promise(resolve => setTimeout(() => resolve(status.textContent), 40));
(async () => {
  anchor.focus();
  await settle();
  assert.equal(popup.hidden, false, 'focusing a reference opens its card');
  assert.deepEqual(loaded, ['assets/cards/Example.js'], 'from the asset of the page it links to');
  assert.equal(anchor.attributes.get('aria-describedby'), 'graded-popup', 'the card describes its reference');
  assert.equal(await spoken(), 'theorem in Example. The identity.',
    'a card that arrives after its reference took the focus is announced, its kind, place and summary');
  let prevented = false;
  const press = (key, modifiers = {}) => dispatch('keydown', { key, ...modifiers, preventDefault() { prevented = true; } });
  press('Tab');
  assert.equal(prevented, false, 'Tab from a reference passes on through the page');
  assert.equal(document.activeElement, anchor);
  press('ArrowDown');
  assert.equal(prevented, false, 'a plain arrow key still scrolls the page');
  press('ArrowDown', { altKey: true });
  assert.equal(prevented, true);
  assert.equal(document.activeElement, popupLink, 'Alt+Down enters the popup');
  press('Tab', { shiftKey: true });
  assert.equal(document.activeElement, anchor, 'Shift+Tab from the first link returns to the reference');
  await settle();
  assert.equal(popup.hidden, false, 'and the popup stays open');
  press('ArrowDown', { altKey: true });
  press('Tab');
  await settle();
  assert.equal(document.activeElement, anchor, 'Tab past the last link returns to the reference');
  assert.equal(popup.hidden, true, 'and closes the popup, so that Tab continues from the reference');
  anchor.focus();
  elsewhere.focus();
  anchor.focus();
  await settle();
  press('ArrowDown', { altKey: true });
  press('Escape');
  await settle();
  assert.equal(document.activeElement, anchor, 'Escape restores the reference focus');
  assert.equal(popup.hidden, true, 'restoring focus must not reopen the dismissed popup');
  assert.equal(anchor.attributes.has('aria-describedby'), false);
  elsewhere.focus();
  status.textContent = '';
  anchor.focus();
  await settle();
  assert.equal(popup.hidden, false, 'a later independent focus opens the card normally');
  assert.equal(await spoken(), '', 'a card already loaded is read as its reference\'s description, not announced');
  dispatch('keydown', { key: 'Escape' });
  assert.equal(popup.hidden, true, 'Escape from the reference also dismisses its card');
  // An asset that cannot be loaded is reported, and asked for again next time.
  failing = true;
  unreachable.focus();
  await settle();
  assert.equal(popup.hidden, false, 'a failed asset still answers in the popup');
  elsewhere.focus();
  failing = false;
  unreachable.focus();
  await settle();
  assert.equal(loaded.filter(src => src === 'assets/cards/Failing.js').length, 2, 'a failed asset is requested again');
  elsewhere.focus();
  transported.focus();
  await settle();
  assert.equal(loaded.at(-1), 'assets/cards/through/Example.js',
    'a transported declaration has its card in the asset of what its page transports');
  elsewhere.focus();
  loaded.length = 0;
  parted.focus();
  await settle();
  await settle();
  assert.deepEqual(loaded, ['assets/cards/Parted.js', 'assets/parts/2/cards/Parted.js', 'assets/parts/3/cards/Parted.js'],
    'an asset in parts is loaded whole, one part after another');
  elsewhere.focus();
  // A finger cannot hover: the first tap shows the card, the second follows.
  let followed = true;
  const tap = () => {
    followed = true;
    dispatch('pointerdown', { pointerType: 'touch' });
    dispatch('click', { target: anchor, preventDefault() { followed = false; } });
  };
  tap();
  await settle();
  assert.equal(followed, false, 'a first tap stays on the page');
  assert.equal(popup.hidden, false, 'and shows the card');
  tap();
  assert.equal(followed, true, 'a second tap follows the link');
  dispatch('keydown', { key: 'Escape' });
  // A click on a source line's number, drawn by the stylesheet, lands on the line.
  const line = { id: 'L12', classList: { contains: name => name === 'line' }, closest: selector => (selector === '.listing' ? {} : null) };
  dispatch('click', { target: line });
  assert.equal(location.hash, 'L12', 'a line number leads to its line');
})().catch(error => { console.error(error); process.exitCode = 1; });
