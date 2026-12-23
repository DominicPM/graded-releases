'use strict';
// What the keyboard and a screen reader reach in the Goals and Library views:
// roving tab stops, the tabs of pinned states, names in terms, and live
// regions that announce only what changed.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { page } = require('./webview');
const { GoalsView } = require('../views/goals');
const { LibraryView } = require('../views/library');
const { contextLabels, presentation } = require('../proof-model');

const css = fs.readFileSync(path.resolve(__dirname, '../media/common.css'), 'utf8');

const goal = (conclusion, assumptions = []) => ({ grade: 'I', conclusion,
  assumptions: assumptions.map(name => ({ name, proposition: { text: `${name} holds`, spans: [] } })) });

/** A proof state at [line] of Claim.grd with [goals]. */
const snapshot = (goals, line = 1) => ({ uri: 'file:///Claim.grd', version: 1, generation: 1, state: 'checked',
  position: { line, character: 0 }, goals });

/** A conclusion naming a constant, then a variable with its type. */
const named = { text: 'flip x', spans: [
  { start: 0, end: 4, token: 'function', entity: { kind: 'constant', name: 'Example.flip' } },
  { start: 5, end: 6, token: 'variable', type: 'flag' }] };

function goalsPage() {
  const p = page({ ids: ['tooltip', 'bar', 'announcement', 'steps', 'notice', 'pins', 'goals', 'keys'], scripts: ['goals.js'] });
  return { ...p,
    show: (current, revision, pins = []) => p.post({ type: 'state', current, model: presentation(current), revision, follow: true,
      pins: pins.map(pin => ({ ...pin, model: presentation(pin.snapshot) })), labels: contextLabels }),
    rows: () => p.nodes.get('goals').querySelectorAll('.row')
      .filter(row => !(row.matches('summary') ? row.parentNode.parentNode : row).closest('details:not([open])')),
    focused: () => p.document.activeElement };
}

test('the judgement, facts and folds are one tab stop that the arrow keys move along', () => {
  const p = goalsPage();
  p.show(snapshot([goal(named, ['h', 'k']), goal(named, ['m'])]), 1);
  const rows = p.rows();
  assert.equal(rows.length, 4, 'the judgement, two facts and the folded goal; that goal\'s fact is not reached');
  assert.deepEqual(rows.map(row => row.tabIndex), [0, -1, -1, -1]);
  rows[0].focus();
  p.press(rows[0], 'ArrowDown');
  assert.equal(p.focused(), rows[1]);
  assert.deepEqual(rows.map(row => row.tabIndex), [-1, 0, -1, -1]);
  p.press(rows[1], 'End');
  assert.equal(p.focused(), rows[3]);
  p.press(rows[3], 'ArrowDown');
  assert.equal(p.focused(), rows[3], 'the last row stays put');
  // → opens the folded goal, adding its fact to the rows the keys reach, and ← closes it again.
  p.press(rows[3], 'ArrowRight');
  assert.equal(rows[3].parentNode.open, true);
  assert.equal(p.rows().length, 5);
  p.press(rows[3], 'ArrowRight');
  assert.equal(p.focused().matches('.entity'), true, '→ on an open fold visits the names in its judgement');
  rows[3].focus();
  p.press(rows[3], 'ArrowLeft');
  assert.equal(p.rows().length, 4);
  p.press(rows[3], 'Home');
  assert.equal(p.focused(), rows[0]);
});

test('an open goal is remembered within its proof and forgotten in another', () => {
  const p = goalsPage();
  const proof = start => ({ ...snapshot([goal({ text: 'first', spans: [] }), goal({ text: 'second', spans: [] }, ['m'])]),
    proofRange: { start: { line: start, character: 0 }, end: { line: start + 5, character: 0 } } });
  p.show(proof(1), 1);
  p.nodes.get('goals').querySelector('details').open = true;
  p.nodes.get('goals').querySelector('details').emit('toggle', {});
  p.show({ ...proof(1), position: { line: 2, character: 0 } }, 2);
  assert.equal(p.nodes.get('goals').querySelector('details').open, true, 'the same proof at another step');
  p.show(proof(10), 3);
  assert.equal(p.nodes.get('goals').querySelector('details').open, false, 'another proof');
});

test('Enter on a fact row inserts its name, which the row offers as its shortcut, and its button inserts it too', () => {
  const p = goalsPage();
  p.show(snapshot([goal(named, ['h'])]), 1);
  const fact = p.rows()[1];
  assert.equal(fact.tagName, 'LI');
  assert.equal(fact.getAttribute('aria-keyshortcuts'), 'Enter');
  assert.match(fact.getAttribute('aria-label'), /^h: h holds/);
  const insert = fact.querySelector('.insert');
  assert.equal(insert.tabIndex, -1, 'the button is for the pointer; the row is the tab stop');
  fact.focus();
  p.press(fact, 'Enter');
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).name], ['insertName', 'h']);
  insert.click();
  assert.equal(p.messages.filter(message => message.type === 'insertName').length, 2);
});

test('the focused row keeps the focus when the view is rebuilt for a new state', () => {
  const p = goalsPage();
  p.show(snapshot([goal(named, ['h', 'k'])]), 1);
  p.rows()[2].focus();
  p.show(snapshot([goal(named, ['h', 'k'])], 2), 2);
  const rows = p.rows();
  assert.equal(p.focused(), rows[2]);
  assert.match(p.text(rows[2]), /\bk\b/);
  assert.deepEqual(rows.map(row => row.tabIndex), [-1, -1, 0]);
});

test('names in a focused row are visited from the keyboard, described, opened with Enter and left with Escape', () => {
  const p = goalsPage();
  p.show(snapshot([goal(named)]), 1);
  const conclusion = p.rows()[0];
  conclusion.focus();
  p.press(conclusion, 'ArrowRight');
  const constant = p.focused();
  assert.equal(constant.dataset.name, 'Example.flip');
  assert.equal(constant.getAttribute('aria-describedby'), 'tooltip');
  const tooltip = p.nodes.get('tooltip');
  assert.match(p.text(tooltip), /flip\s+constant in Example/);
  assert.match(p.text(tooltip), /Enter to open/);
  p.press(constant, 'ArrowRight');
  assert.equal(p.focused().dataset.type, 'flag');
  assert.match(p.text(tooltip), /x\s+:\s+flag/);
  p.press(p.focused(), 'ArrowLeft');
  assert.equal(p.focused(), constant);
  p.press(constant, 'Enter');
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).name], ['entity', 'Example.flip']);
  const count = p.messages.length;
  p.press(constant, 'Escape');
  assert.equal(p.focused(), conclusion);
  assert.equal(p.messages.length, count, 'Escape on a name returns to its row, not to the source');
  p.press(conclusion, 'Escape');
  assert.equal(p.messages.at(-1).type, 'returnFocus');
});

test('pinned states are a tablist: one tab stop, arrow keys select and wrap, the goals are its panel', () => {
  const p = goalsPage();
  const pinned = { ...snapshot([goal({ text: 'pinned', spans: [] })], 7), uri: 'file:///Pinned.grd' };
  p.show(snapshot([goal({ text: 'cursor', spans: [] })]), 1, [{ id: 1, tracked: false, snapshot: pinned }]);
  const tabs = () => p.nodes.get('pins').querySelectorAll('.tab');
  assert.deepEqual(tabs().map(tab => [tab.tabIndex, tab.getAttribute('aria-selected')]), [[0, 'true'], [-1, 'false']]);
  assert.ok(tabs().every(tab => tab.getAttribute('aria-controls') === 'goals'));
  assert.equal(p.nodes.get('goals').getAttribute('role'), 'tabpanel');
  tabs()[0].focus();
  p.press(tabs()[0], 'ArrowRight');
  assert.deepEqual(tabs().map(tab => [tab.tabIndex, tab.getAttribute('aria-selected')]), [[-1, 'false'], [0, 'true']]);
  assert.equal(p.focused(), tabs()[1], 'the focus follows the selection across the rebuilt tabs');
  assert.match(p.text(p.nodes.get('bar')), /Pinned\.grd/);
  p.press(tabs()[1], 'ArrowRight');
  assert.equal(p.focused(), tabs()[0], 'the last tab wraps round to the first');
  p.press(tabs()[0], 'End');
  assert.equal(p.focused(), tabs()[1]);
  p.press(tabs()[1], 'Home');
  assert.equal(p.focused(), tabs()[0]);
  assert.equal(p.nodes.get('pins').querySelectorAll('[tabindex="0"]').length, 1, 'a pin\'s remove button is not a tab stop');
  p.press(tabs()[0], 'Delete');
  assert.notEqual(p.messages.at(-1)?.type, 'unpin', 'the cursor\'s tab cannot be removed');
  p.press(tabs()[1], 'Delete');
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).id], ['unpin', 1]);
  p.show(snapshot([goal({ text: 'cursor', spans: [] })]), 2);
  assert.equal(p.nodes.get('goals').getAttribute('role'), null, 'without tabs there is no tab panel');
});

test('the header is updated in place and announces only a changed state or goal count', () => {
  const body = new GoalsView({}, {}, () => {}, error => { throw error; }).page.body;
  assert.doesNotMatch(body, /id="bar"[^>]*aria-live/);
  const p = goalsPage();
  const region = p.nodes.get('announcement');
  const said = [];
  Object.defineProperty(region, 'textContent', { get: () => said.at(-1), set: text => said.push(text) });
  const stepping = (line, observation) => ({ ...snapshot([goal(named)], line), phase: 'after', observation,
    observations: [{ id: 0, phase: 'before', goalCount: 1 }, { id: 1, phase: 'after', goalCount: 1 }, { id: 2, phase: 'after', goalCount: 1 }] });
  p.show(stepping(1, 1), 1);
  const bar = p.nodes.get('bar');
  const parts = [...bar.children];
  const next = bar.querySelectorAll('button').find(button => button.title === 'Next step');
  next.focus();
  p.show(stepping(2, 2), 2);
  assert.deepEqual([...bar.children], parts, 'the header keeps its elements');
  assert.equal(next.disabled, true);
  p.show(stepping(1, 1), 3);
  assert.equal(p.focused(), next, 'a step button keeps the focus across renders');
  assert.deepEqual(said, ['Checked, 1 goal'], 'moving the cursor within the proof announces nothing new');
  p.show({ ...snapshot([goal(named), goal(named)], 1), state: 'failed' }, 4);
  assert.deepEqual(said, ['Checked, 1 goal', 'Failed, 2 goals']);
});

test('the steps strip is one tab stop that the arrow keys move along, and keeps the focus across renders', () => {
  const p = goalsPage();
  const stepping = (observation, count, failed) => ({ ...snapshot([goal(named)], observation + 1), phase: 'after', observation,
    observations: Array.from({ length: count }, (_, id) => ({ id, phase: id === failed ? 'failed' : id ? 'after' : 'before', goalCount: 1 })) });
  const strip = p.nodes.get('steps');
  p.show(stepping(0, 3), 1);
  assert.match(new GoalsView({}, {}, () => {}, () => {}).page.body, /id="steps" role="slider"[^>]*aria-describedby="steps-legend"/);
  assert.equal(strip.tabIndex, 0);
  assert.equal(strip.querySelectorAll('[tabindex]').length, 0, 'its segments are not tab stops');
  assert.deepEqual([strip.getAttribute('aria-valuenow'), strip.getAttribute('aria-valuemax')], ['1', '3']);
  // The stepper, the strip and the keys count the same states, one for each observation the server sends.
  assert.equal(p.nodes.get('bar').querySelector('.step-number').textContent, '1/3');
  assert.equal(strip.children.length, 3);
  strip.focus();
  p.press(strip, 'ArrowRight');
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).id], ['observation', 1]);
  p.press(strip, 'End');
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).id], ['observation', 2]);
  const count = p.messages.length;
  p.press(strip, 'ArrowLeft');
  assert.equal(p.messages.length, count, 'there is no step before the first');
  p.show(stepping(2, 3, 2), 2);
  assert.equal(p.focused(), strip, 'the strip keeps the focus');
  assert.match(strip.getAttribute('aria-valuetext'), /Step 3 of 3: the step failed/);
  assert.ok(strip.children[2].classList.contains('failed') && strip.children[2].classList.contains('current'),
    'the shown step keeps the mark of its phase');
  strip.children[0].click();
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).id], ['observation', 0]);
  p.show(snapshot([goal(named)], 1), 3);
  assert.equal(strip.hidden, true, 'a proof of one step has no strip');
});

test('a proof with more steps than fit draws a segment for each run of them', () => {
  const p = goalsPage();
  const strip = p.nodes.get('steps');
  strip.clientWidth = 120;
  const observations = Array.from({ length: 160 }, (_, id) => ({ id, phase: id === 37 ? 'failed' : 'after', goalCount: 1 }));
  p.show({ ...snapshot([goal(named)]), phase: 'after', observation: 100, observations }, 1);
  assert.ok(strip.children.length * 6 <= 120, `${strip.children.length} segments fit`);
  assert.equal(strip.querySelectorAll('.failed').length, 1, 'a run with a failed step is drawn as failed');
  const shown = strip.querySelectorAll('.current');
  assert.equal(shown.length, 1);
  assert.equal(shown[0].dataset.observation, '100');
});

test('the Library announces the count of facts found, never the facts', () => {
  const body = new LibraryView({}, {}, () => {}, error => { throw error; }).page.body;
  assert.doesNotMatch(body, /id="results"[^>]*aria-live/);
  assert.match(body, /id="found"[^>]*role="status"/);
  const p = page({ ids: ['tooltip', 'search', 'query', 'pattern', 'compatible', 'context', 'found', 'results'], scripts: ['library.js'] });
  const said = [];
  Object.defineProperty(p.nodes.get('found'), 'textContent', { get: () => said.at(-1), set: text => said.push(text) });
  const item = name => ({ name: `Example.${name}`, reference: name, grade: { label: 'I' },
    statement: { text: name, spans: [{ start: 0, end: name.length, token: 'function', entity: { kind: 'constant', name: `Example.${name}` } }] } });
  const result = { total: 2, complete: true, items: [item('first'), item('second')] };
  p.post({ type: 'state', at: 'Claim.grd:2:1', result });
  p.post({ type: 'state', at: 'Claim.grd:3:1', result });
  assert.deepEqual(said, ['2 matching facts']);
  // Enter on a row inserts it; on one of its names, it opens that name instead.
  const row = p.nodes.get('results').querySelector('.fact-row');
  row.focus();
  p.press(row, 'Enter');
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).name], ['insertName', 'first']);
  p.press(row, 'ArrowRight');
  p.press(p.document.activeElement, 'Enter');
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).name], ['entity', 'Example.first']);
  assert.equal(p.messages.filter(message => message.type === 'insertName').length, 1);
});

test('a new state with the same facts leaves the rows, and the keyboard on one of them, where they are', () => {
  const p = page({ ids: ['tooltip', 'search', 'query', 'pattern', 'compatible', 'context', 'found', 'results'], scripts: ['library.js'] });
  const item = name => ({ name: `Example.${name}`, reference: name, grade: { label: 'I' }, statement: { text: name, spans: [] } });
  const result = { total: 2, complete: true, items: [item('first'), item('second')] };
  p.post({ type: 'state', at: 'Claim.grd:2:1', result });
  const [row] = p.nodes.get('results').querySelectorAll('.fact-row');
  row.focus();
  // The cursor moving in the editor publishes the state again, with the facts as they were.
  p.post({ type: 'state', at: 'Claim.grd:3:1', result: structuredClone(result) });
  assert.equal(p.nodes.get('results').querySelectorAll('.fact-row')[0], row, 'the same row is still there');
  assert.equal(p.document.activeElement, row);
  p.post({ type: 'state', at: 'Claim.grd:3:1', result: { ...result, items: [item('third')], total: 1 } });
  assert.equal(p.nodes.get('results').querySelectorAll('.fact-row').length, 1, 'other facts replace them');
});

test('the Goals view says when the state at the cursor could not be read, keeps what it showed and offers to ask again', () => {
  const view = new GoalsView({}, {}, () => {}, error => { throw error; });
  const p = goalsPage();
  view.update(snapshot([goal(named)]));
  view.requestFailed('The proof state could not be read: Internal error');
  p.post({ type: 'state', ...view.state() });
  const callout = p.nodes.get('notice').querySelector('.callout.error');
  assert.match(p.text(callout), /could not be read: Internal error/);
  assert.match(p.text(p.nodes.get('goals')), /flip/, 'what was shown stays');
  for (const button of callout.querySelectorAll('button')) button.click();
  assert.deepEqual(p.messages.slice(-2).map(message => message.type), ['retry', 'showOutput']);
  view.update(snapshot([goal(named)]));
  p.post({ type: 'state', ...view.state() });
  assert.equal(p.nodes.get('notice').querySelector('.callout.error'), null);
});

test('the Goals view says why it could not read the state when nothing else about it has changed', () => {
  const failing = 'The proof state could not be read: Internal error';
  const callout = p => p.nodes.get('notice').querySelector('.callout.error');
  const view = new GoalsView({}, {}, () => {}, error => { throw error; });
  const p = goalsPage();
  p.post({ type: 'state', ...view.state() });
  view.requestFailed(failing);
  p.post({ type: 'state', ...view.state() });
  assert.match(p.text(callout(p)), /could not be read/, 'with nothing shown yet');
  const stale = new GoalsView({}, {}, () => {}, error => { throw error; });
  const q = goalsPage();
  stale.update(snapshot([goal(named)]));
  stale.invalidate(() => true);
  q.post({ type: 'state', ...stale.state() });
  stale.requestFailed(failing);
  q.post({ type: 'state', ...stale.state() });
  assert.match(q.text(callout(q)), /could not be read/, 'with a state already out of date');
});

test('the Library says where its results were found once the cursor has left', () => {
  const p = page({ ids: ['tooltip', 'search', 'query', 'pattern', 'compatible', 'context', 'found', 'results'], scripts: ['library.js'] });
  const result = { items: [], total: 0, at: 'Claim.grd:3:1' };
  p.post({ type: 'state', at: 'Claim.grd:3:1', result });
  assert.equal(p.nodes.get('context').textContent, 'Facts visible at Claim.grd:3:1');
  p.post({ type: 'state', at: 'Claim.grd:9:1', result });
  assert.equal(p.nodes.get('context').textContent, 'Facts visible at Claim.grd:3:1; the cursor has since moved to Claim.grd:9:1');
});

test('a Library page made again keeps its search and applies a request only once', () => {
  const ids = ['tooltip', 'search', 'query', 'pattern', 'compatible', 'context', 'found', 'results'];
  const p = page({ ids, scripts: ['library.js'] });
  const prefilled = { serial: 1, query: 'add_comm' };
  p.post({ type: 'state', at: 'Claim.grd:3:1', prefilled });
  assert.equal(p.nodes.get('query').value, 'add_comm');
  p.nodes.get('pattern').value = '_ + _';
  p.nodes.get('pattern').dispatch('input', {});
  const again = page({ ids, scripts: ['library.js'], saved: p.saved() });
  assert.equal(again.nodes.get('query').value, 'add_comm');
  assert.equal(again.nodes.get('pattern').value, '_ + _');
  again.nodes.get('query').value = 'mul';
  again.post({ type: 'state', at: 'Claim.grd:3:1', prefilled });
  assert.equal(again.nodes.get('query').value, 'mul');
  assert.equal(again.document.activeElement, again.document.body);
});

test('a new state from the extension leaves the symbol being described', () => {
  const p = page({ ids: ['symbols', 'rail', 'filter', 'palette', 'detail'], scripts: ['symbols.js'] });
  const { palette } = require('../mathematical-symbols');
  p.nodes.get('filter').value = '';
  p.post({ type: 'palette', symbols: palette.symbols, categories: palette.categories });
  p.post({ type: 'state', recent: [] });
  const keys = [...p.nodes.get('palette').querySelectorAll('.key')];
  // Each category tab controls the palette, a tab panel named after the category shown.
  const tabs = p.nodes.get('rail').querySelectorAll('.tab');
  assert.ok(tabs.length > 1 && tabs.every(tab => tab.getAttribute('aria-controls') === 'palette'));
  assert.equal(p.nodes.get('palette').getAttribute('aria-label'), 'Logic');
  keys[3].dispatch('mouseenter', {});
  const described = p.text(p.nodes.get('detail'));
  p.post({ type: 'state', recent: ['∀'] });
  assert.equal(p.text(p.nodes.get('detail')), described);
});

test('searching the Symbols palette finds by word, abbreviation and code point, and the arrow keys walk the result', () => {
  const p = page({ ids: ['symbols', 'rail', 'filter', 'palette', 'detail'], scripts: ['symbols.js'] });
  const { palette } = require('../mathematical-symbols');
  const filter = p.nodes.get('filter');
  filter.value = '';
  p.post({ type: 'palette', symbols: palette.symbols, categories: palette.categories });
  p.post({ type: 'state', recent: [] });
  const glyphs = () => [...p.nodes.get('palette').querySelectorAll('.glyph')].map(node => p.text(node));
  const search = text => { filter.value = text; filter.dispatch('input', {}); };
  search('\\forall');
  assert.equal(glyphs()[0], '∀');
  search('U+2200');
  assert.equal(glyphs()[0], '∀');
  search('for all');
  assert.ok(glyphs().includes('∀'));
  search('no such symbol at all');
  assert.equal(glyphs().length, 0);
  assert.match(p.text(p.nodes.get('palette')), /No symbol matches/);
  search('arrow');
  const keys = () => [...p.nodes.get('palette').querySelectorAll('.key')];
  keys()[0].focus();
  p.press(keys()[0], 'ArrowRight');
  assert.equal(p.document.activeElement, keys()[1]);
  p.press(keys()[1], 'ArrowLeft');
  assert.equal(p.document.activeElement, keys()[0]);
  // Enter inserts and returns to the theory; Shift+Enter inserts and stays here.
  const inserts = () => p.messages.filter(message => message.type === 'insert').map(({ symbol, stay }) => [symbol, stay]);
  keys()[0].dispatch('keydown', { key: 'Enter', shiftKey: true });
  keys()[1].dispatch('click', { shiftKey: false });
  assert.deepEqual(inserts(), [[p.text(keys()[0].querySelector('.glyph')), true], [p.text(keys()[1].querySelector('.glyph')), false]]);
  p.press(keys()[0], 'Enter');
  filter.dispatch('keydown', { key: 'Escape' });
  assert.equal(filter.value, '');
});

test('the arrow keys move up and down the Symbols palette by position, as its rows are laid out', () => {
  const p = page({ ids: ['symbols', 'rail', 'filter', 'palette', 'detail'], scripts: ['symbols.js'] });
  const { palette } = require('../mathematical-symbols');
  p.nodes.get('filter').value = '';
  p.post({ type: 'palette', symbols: palette.symbols, categories: palette.categories });
  p.post({ type: 'state', recent: [] });
  // Lay the keys out four to a row, 20 pixels apart each way.
  const keys = [...p.nodes.get('palette').querySelectorAll('.key')].slice(0, 12);
  keys.forEach((key, index) => {
    const left = (index % 4) * 20, top = Math.floor(index / 4) * 20;
    key.getBoundingClientRect = () => ({ left, top, right: left + 16, bottom: top + 16, width: 16, height: 16 });
  });
  keys[5].focus();
  p.press(keys[5], 'ArrowDown');
  assert.equal(p.document.activeElement, keys[9]);
  p.press(keys[9], 'ArrowUp');
  p.press(keys[5], 'ArrowUp');
  assert.equal(p.document.activeElement, keys[1]);
  // Nothing lies above the first row.
  p.press(keys[1], 'ArrowUp');
  assert.equal(p.document.activeElement, keys[1]);
});

test('a Symbols page made again on the notation in scope asks for it once', () => {
  const p = page({ ids: ['symbols', 'rail', 'filter', 'palette', 'detail'], scripts: ['symbols.js'], saved: { category: 'In scope' } });
  const { palette } = require('../mathematical-symbols');
  p.nodes.get('filter').value = '';
  p.post({ type: 'palette', symbols: palette.symbols, categories: palette.categories });
  p.post({ type: 'state', recent: [] });
  // Asking clears the listing, whose publication must not ask again.
  p.post({ type: 'state', recent: [] });
  assert.equal(p.messages.filter(message => message.type === 'notation').length, 1);
  p.post({ type: 'state', recent: [], notation: { message: 'Open a Graded theory to see the notation in scope at the cursor.' } });
  assert.match(p.text(p.nodes.get('palette')), /Open a Graded theory/);
});

test('the Symbols page keeps the palette it is sent once, and says when the notation in scope could not be read', () => {
  const p = page({ ids: ['symbols', 'rail', 'filter', 'palette', 'detail'], scripts: ['symbols.js'] });
  const { palette } = require('../mathematical-symbols');
  p.nodes.get('filter').value = '';
  p.post({ type: 'palette', symbols: palette.symbols, categories: palette.categories });
  p.post({ type: 'state', recent: [] });
  const keys = () => p.nodes.get('palette').querySelectorAll('.key');
  assert.ok(keys().length > 0);
  p.post({ type: 'state', recent: ['∀'] });
  assert.ok(keys().length > 0, 'a later state without the palette still shows it');
  p.post({ type: 'state', recent: [], notation: { at: 'Claim.grd:3:1', failure: 'Internal error' } });
  [...p.nodes.get('rail').querySelectorAll('.tab')].at(-1).click();
  const callout = p.nodes.get('palette').querySelector('.callout.error');
  assert.match(p.text(callout), /The notation in scope at Claim\.grd:3:1 could not be read: Internal error\./);
  for (const button of callout.querySelectorAll('button')) button.click();
  assert.deepEqual(p.messages.slice(-2).map(message => message.type), ['notation', 'showOutput']);
});

test('a Library fact beyond the goal\'s allowance says so in words, and its Insert button is no Tab stop', () => {
  const p = page({ ids: ['tooltip', 'search', 'query', 'pattern', 'compatible', 'context', 'found', 'results'], scripts: ['library.js'] });
  const statement = { text: 'P', spans: [] };
  p.post({ type: 'state', at: 'Claim.grd:2:1', result: { total: 2, complete: true, items: [
    { name: 'Example.within', reference: 'within', grade: { label: 'I' }, compatible: true, statement },
    { name: 'Example.beyond', reference: 'beyond', grade: { label: 'C' }, compatible: false, statement }] } });
  const [within, beyond] = p.nodes.get('results').querySelectorAll('.fact-row');
  assert.equal(within.querySelector('.warning'), null);
  assert.match(p.text(beyond.querySelector('.fact-head')), /beyond\s+C\s+⚠︎ not within the goal’s allowance/);
  const insert = beyond.querySelector('.insert');
  assert.equal(insert.parentNode, beyond, 'the button is over the row, not in the line of its name');
  assert.equal(insert.tabIndex, -1);
  insert.click();
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).name], ['insertName', 'beyond']);
});

test('key caps do not move for a reader who asks for reduced motion', () => {
  const reduced = [...css.matchAll(/@media \(prefers-reduced-motion: reduce\) \{([\s\S]*?)\n\}/g)].map(match => match[1]).join('\n');
  assert.match(reduced, /\.key \{ transition: none; \}/);
  assert.match(reduced, /transform: none/);
});

test('the header is one toolbar tab stop, and its keys are listed on request and closed with Escape', () => {
  const p = goalsPage();
  p.show({ ...snapshot([goal(named)]), phase: 'after', observation: 1,
    observations: [{ id: 0, phase: 'before', goalCount: 1 }, { id: 1, phase: 'after', goalCount: 1 }, { id: 2, phase: 'after', goalCount: 1 }] }, 1);
  const bar = p.nodes.get('bar');
  const stops = () => bar.querySelectorAll('button').filter(button => button.tabIndex === 0);
  assert.equal(stops().length, 1);
  const first = stops()[0];
  first.focus();
  p.press(first, 'End');
  const help = p.focused();
  assert.equal(help.getAttribute('aria-label'), 'Keyboard');
  assert.deepEqual(stops(), [help]);
  const keys = p.nodes.get('keys');
  assert.equal(keys.hidden, true, 'the keys are not listed until asked for');
  help.click();
  assert.equal(keys.hidden, false);
  assert.equal(help.getAttribute('aria-expanded'), 'true');
  assert.match(p.text(keys), /Esc/);
  const count = p.messages.length;
  p.press(help, 'Escape');
  assert.equal(keys.hidden, true);
  assert.equal(p.focused(), help);
  assert.equal(p.messages.length, count, 'closing the list does not leave the view');
  const follow = bar.querySelectorAll('button').find(button => button.getAttribute('aria-label') === 'Follow the cursor');
  assert.equal(follow.getAttribute('aria-pressed'), 'true');
  follow.click();
  assert.equal(p.messages.at(-1).type, 'stopFollowing');
});

test('a tooltip\'s documentation is prose in the interface font, with its code spans set as terms', () => {
  // The rules that decide each, last first as the cascade reads them; the page's fake document lays nothing out.
  const font = selector => [...css.replace(/\/\*[\s\S]*?\*\//g, '').matchAll(/([^{}]+)\{([^}]*)\}/g)]
    .filter(([, selectors]) => selectors.split(',').map(part => part.trim()).includes(selector))
    .map(([, , body]) => /font-family:\s*([^;]+);/.exec(body)?.[1]).filter(Boolean).at(-1);
  assert.equal(font('#tooltip .documentation'), 'var(--vscode-font-family)');
  assert.equal(font('#tooltip .documentation :not(pre) > code'), 'var(--term-font)');
});

test('spans are UTF-16 offsets, so a term with astral characters is cut where the server cut it', () => {
  // 𝜎 and 𝐶 are one character but two UTF-16 code units each: the spans are of code units, not characters.
  const text = '𝜎 ∘ 𝐶 = 𝜎';
  const astral = { text, spans: [
    { start: 0, end: 2, token: 'variable', type: 'Σ' },
    { start: 5, end: 7, token: 'function', entity: { kind: 'constant', name: 'Example.C' } },
    { start: 10, end: 12, token: 'variable', type: 'Σ' }] };
  assert.equal(text.slice(5, 7), '𝐶');
  const p = goalsPage();
  p.show(snapshot([goal(astral)]), 1);
  const shown = p.nodes.get('goals').querySelectorAll('.tok');
  assert.deepEqual(shown.map(node => node.textContent), ['𝜎', '𝐶', '𝜎']);
  assert.deepEqual(shown.map(node => [...node.textContent].length), [1, 1, 1]);
  const named = p.nodes.get('goals').querySelectorAll('.entity');
  assert.equal(named.length, 1);
  assert.equal(named[0].textContent, '𝐶');
  assert.equal(named[0].dataset.name, 'Example.C');
});

test('a span that does not fit its text, counted in UTF-16 code units, makes the whole reply unreadable', () => {
  const { validTerm } = require('../proof-model');
  const text = '𝜎 ∘ 𝐶';
  assert.equal(text.length, 7);
  assert.equal(validTerm({ text, spans: [{ start: 5, end: 7, token: 'variable' }] }), true);
  // Counting characters, as a client that read the offsets as code points would, the same span would lie beyond the end.
  assert.equal(validTerm({ text, spans: [{ start: 5, end: 8, token: 'variable' }] }), false);
});
