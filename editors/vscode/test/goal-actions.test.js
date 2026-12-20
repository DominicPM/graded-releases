'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const vm = require('node:vm');
const { GoalsView } = require('../views/goals');
const { contextLabels, presentation } = require('../proof-model');
const { page: webviewPage } = require('./webview');

/** The elements of the Goals view's page. */
const goalsIds = ['tooltip', 'bar', 'announcement', 'steps', 'notice', 'pins', 'goals', 'keys'];

const snapshot = name => ({ uri: `file:///${name}.grd`, version: 1, generation: 1,
  state: 'checked', position: { line: 1, character: 0 },
  goals: [{ grade: 'I', conclusion: { text: name, spans: [] } }] });

test('a pin whose place is deleted keeps what it showed as a frozen state, and an out-of-date state cannot be pinned', () => {
  const view = new GoalsView({}, {}, () => {}, error => { throw error; });
  view.update(snapshot('Claim'));
  view.pin(true);
  const uri = 'file:///Claim.grd';
  const removing = [{ range: { start: { line: 0, character: 0 }, end: { line: 3, character: 0 } }, text: '' }];
  view.relocatePins(uri, removing);
  assert.equal(view.pins[0].tracked, false);
  assert.equal(view.pins[0].anchor, undefined);
  assert.equal(view.pins[0].snapshot.uri, uri);
  view.invalidate(() => true);
  view.pin(false);
  assert.equal(view.pins.length, 1);
});

test('a state is said to be edited only when its text was', () => {
  const view = new GoalsView({}, {}, () => {}, error => { throw error; });
  const p = page();
  view.update(snapshot('Claim'));
  view.invalidate(() => true);
  p.post({ type: 'state', ...view.state() });
  assert.match(p.text(p.nodes.get('bar')), /Out of date/);
  const edited = new GoalsView({}, {}, () => {}, error => { throw error; });
  const q = page();
  edited.update(snapshot('Claim'));
  edited.invalidate(() => true, true);
  q.post({ type: 'state', ...edited.state() });
  assert.match(q.text(q.nodes.get('bar')), /Editing/);
});

test('the actions on a pin apply to that pin, and only from the presentation they were made from', async () => {
  const calls = [];
  const view = new GoalsView({}, {}, (...args) => calls.push(args), error => { throw error; });
  view.update(snapshot('First'));
  view.pin(true);
  const [{ id }] = view.pins;
  view.update(snapshot('Second'));
  const { revision } = view.state();
  await view.dispatch({ type: 'compare', id, revision: revision - 1 });
  assert.equal(view.state().result, undefined);
  await view.dispatch({ type: 'compare', id, revision });
  assert.equal(view.state().result.pin, id);
  await view.dispatch({ type: 'dismiss' });
  assert.equal(view.state().result, undefined);
  await view.dispatch({ type: 'pinSource', id, revision });
  assert.deepEqual([calls[0][0], calls[0][1].uri], ['source', 'file:///First.grd']);
  await view.dispatch({ type: 'recheckPin', id, revision });
  assert.deepEqual([calls[1][0], calls[1][1].uri], ['recheckPin', 'file:///First.grd']);
  await view.dispatch({ type: 'pin', revision: revision - 1 });
  assert.equal(view.pins.length, 1);
  await view.dispatch({ type: 'pin', revision });
  assert.equal(view.pins.length, 2);
  await view.dispatch({ type: 'unpin', id });
  assert.deepEqual(view.pins.map(pin => pin.snapshot.uri), ['file:///Second.grd']);
});

test('a full row of pins says so when another is asked for', () => {
  const view = new GoalsView({}, {}, () => {}, error => { throw error; });
  view.update(snapshot('Claim'));
  for (let i = 0; i < 9; ++i) view.pin(true);
  assert.equal(view.pins.length, 8);
  assert.match(view.state().result.message, /At most 8/);
});

test('outdating what is already out of date publishes nothing', () => {
  const view = new GoalsView({}, {}, () => {}, error => { throw error; });
  let published = 0;
  view.publish = () => { ++published; };
  view.update(snapshot('Claim'));
  view.invalidate(() => true);
  const { revision } = view.state();
  const before = published;
  view.invalidate(() => true);
  view.invalidate(uri => uri === 'file:///Other.grd');
  assert.equal(published, before);
  assert.equal(view.state().revision, revision);
});

test('the host rejects actions from a presentation replaced or invalidated since it was rendered', async () => {
  const calls = [];
  const view = new GoalsView({}, {}, (...args) => calls.push(args), error => { throw error; });
  const before = snapshot('Before');
  view.update(before);
  const oldRevision = view.state().revision;
  const after = snapshot('After');
  view.update(after);
  for (const type of ['source', 'step', 'insertName', 'documentation', 'follow']) {
    await view.dispatch({ type, revision: oldRevision });
  }
  assert.equal(calls.length, 0);
  const revision = view.state().revision;
  await view.dispatch({ type: 'step', revision, delta: 1 });
  assert.equal(calls.length, 1);
  assert.equal(calls[0][1], after);
  view.invalidate(uri => uri === after.uri);
  await view.dispatch({ type: 'insertName', revision, name: 'h' });
  assert.equal(calls.length, 1);
});

test('the host publishes a presentation beside each snapshot, and pins carry their own', () => {
  const view = new GoalsView({}, {}, () => {}, error => { throw error; });
  view.update(snapshot('Claim'));
  view.pin(true);
  const state = view.state();
  assert.equal(state.model.goals[0].conclusion.text, 'Claim');
  assert.equal(state.pins[0].model.goals[0].conclusion.text, 'Claim');
  assert.equal(state.pins[0].tracked, true);
});

test('pin actions name their snapshot and never step or mutate the cursor proof', async () => {
  const calls = [];
  const reported = [];
  const view = new GoalsView({}, {}, (...args) => calls.push(args), error => reported.push(error.message));
  view.update(snapshot('Pinned'));
  view.pin(false);
  view.update(snapshot('Cursor'));
  const revision = view.state().revision;
  for (const type of ['source', 'entity', 'documentation']) {
    await view.dispatch({ type, pin: 1, revision });
    assert.equal(calls.at(-1)[1].uri, 'file:///Pinned.grd');
  }
  for (const type of ['step', 'steps', 'observation', 'insertName']) await view.dispatch({ type, pin: 1, revision });
  await view.dispatch({ type: 'source', pin: 99, revision });
  assert.deepEqual(reported, []);
  // The page sends no other actions: another comes from a page out of step with its view, and is reported.
  for (const type of ['definition', 'refresh']) await view.dispatch({ type, revision });
  await view.dispatch({ revision });
  assert.equal(calls.length, 3);
  assert.deepEqual(reported, ['The Goals view received a message of an unknown kind: "definition".',
    'The Goals view received a message of an unknown kind: "refresh".',
    `The Goals view received a message of an unknown kind: {"revision":${revision}}.`]);
  view.invalidate(uri => uri === 'file:///Pinned.grd');
  assert.equal(view.state().pins[0].snapshot.stale, true);
  assert.ok(!view.state().current.stale, 'invalidating a pin does not invalidate another current proof');
  assert.ok(view.state().revision > revision);
  await view.dispatch({ type: 'source', pin: 1, revision });
  assert.equal(calls.length, 3);
});

test('a tracked pin refresh rejects actions deferred from its previous presentation', async () => {
  const calls = [];
  const view = new GoalsView({}, {}, (...args) => calls.push(args), error => { throw error; });
  view.update(snapshot('Before'));
  view.pin(true);
  const oldRevision = view.state().revision;
  view.updatePin(1, snapshot('After'), false);
  await view.dispatch({ type: 'entity', pin: 1, revision: oldRevision });
  assert.equal(calls.length, 0);
  await view.dispatch({ type: 'entity', pin: 1, revision: view.state().revision });
  assert.equal(calls.at(-1)[1].uri, 'file:///After.grd');
  await view.dispatch({ type: 'unpin', id: 1, revision: view.state().revision });
  const revision = view.state().revision;
  view.updatePin(1, snapshot('Removed'), false);
  assert.equal(view.state().pins.length, 0);
  assert.equal(view.state().revision, revision);
});

/** The real term and goal scripts, on a page whose events are delivered deterministically. */
function page() {
  const p = webviewPage({ ids: goalsIds, scripts: ['goals.js'] });
  return { ...p,
    documentation: data => p.post(data),
    update: (current, revision, previous, pins = []) => p.post({
      type: 'state', current, model: presentation(current, previous), revision, follow: true, pins, labels: contextLabels }),
    select: () => p.select(p.nodes.get('goals')),
    key: key => p.document.emit('keydown', { key, target: p.document.body, preventDefault() {} }),
    contextSend: () => vm.runInContext("graded.send('documentation', { name: 'Example' })", p.context)
  };
}

test('selecting a pin binds header and term actions to it and removes live proof stepping', () => {
  const p = page();
  const pinned = { ...snapshot('Pinned'), phase: 'after', observation: 0,
    observations: [{ id: 0, phase: 'before', goalCount: 1 }, { id: 1, phase: 'after', goalCount: 0 }] };
  p.update(snapshot('Cursor'), 3, undefined, [{ id: 1, tracked: false, snapshot: pinned, model: presentation(pinned) }]);
  p.nodes.get('pins').querySelectorAll('.tab')[1].emit('click', {});
  const bar = p.nodes.get('bar');
  assert.match(p.text(bar), /Pinned/);
  assert.doesNotMatch(p.text(bar), /step \d/);
  bar.querySelector('.place').emit('click', {});
  assert.equal(p.messages.at(-1).type, 'source');
  assert.equal(p.messages.at(-1).pin, 1);
  p.contextSend();
  assert.equal(p.messages.at(-1).pin, 1);
  const count = p.messages.length;
  p.key(']');
  assert.equal(p.messages.length, count);
  p.update(snapshot('Cursor'), 4, undefined, [{ id: 1, tracked: false, stale: true, snapshot: pinned, model: presentation(pinned) }]);
  assert.match(p.text(p.nodes.get('bar')), /Out of date/);
  const leave = p.nodes.get('notice').querySelectorAll('button').find(node => node.textContent === 'Show the cursor');
  assert.equal(p.nodes.get('notice').querySelectorAll('button').length, 1, 'a frozen state cannot be checked again');
  leave.emit('click', {});
  assert.match(p.text(p.nodes.get('bar')), /Cursor/);
  assert.equal(p.messages.at(-1).type, 'follow');
  assert.equal(p.messages.at(-1).pin, undefined);
  p.contextSend();
  assert.equal(p.messages.at(-1).pin, undefined);
});

test('an out-of-date pin can be checked again, and a pin compared with the cursor shows its changes beside it', () => {
  const p = page();
  const pinned = snapshot('Pinned');
  const pins = (extra = {}) => [{ id: 1, tracked: true, stale: true, snapshot: pinned, model: presentation(pinned), ...extra }];
  p.update(snapshot('Cursor'), 1, undefined, pins());
  p.nodes.get('pins').querySelectorAll('.tab')[1].emit('click', {});
  const again = p.nodes.get('notice').querySelectorAll('button').find(node => node.textContent === 'Check again');
  again.emit('click', {});
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).id], ['recheckPin', 1]);
  const compare = p.nodes.get('goals').querySelectorAll('button').find(node => node.textContent === 'Compare with cursor');
  compare.emit('click', {});
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).id], ['compare', 1]);
  const term = text => ({ text, spans: [] });
  const difference = { removed: [{ section: 'Goal 1', item: { name: '⊢', separator: ' ', term: term('Pinned') }, line: 'Goal 1: ⊢ Pinned' }],
    added: [{ section: 'Goal 1', item: { name: '⊢', separator: ' ', term: term('Cursor') }, line: 'Goal 1: ⊢ Cursor' }] };
  p.post({ type: 'state', current: snapshot('Cursor'), model: presentation(snapshot('Cursor')), revision: 2, follow: true,
    pins: pins({ stale: false }), labels: contextLabels, result: { pin: 1, difference } });
  const changes = p.nodes.get('goals').querySelector('.compare');
  assert.ok(changes, 'the comparison is shown in the pin\'s view');
  assert.deepEqual(changes.querySelectorAll('.change').map(line => [line.className, line.getAttribute('aria-label')]),
    [['change change-removed', 'removed: Goal 1: ⊢ Pinned'], ['change change-added', 'added: Goal 1: ⊢ Cursor']]);
  assert.equal(p.text(p.nodes.get('announcement')), 'Compared with the cursor: 1 removed, 1 added');
  changes.querySelector('.close').emit('click', {});
  assert.equal(p.messages.at(-1).type, 'dismiss');
});

test('selected text defers rendering and actions retain the visible revision until selection clears', () => {
  const p = page();
  p.update(snapshot('Before'), 1);
  const displayed = p.nodes.get('goals').children[0];
  p.select();
  p.update(snapshot('After'), 2);
  assert.equal(p.nodes.get('goals').children[0], displayed);
  const count = p.messages.length;
  p.key(']');
  assert.equal(p.messages.length, count);
  p.contextSend();
  assert.equal(p.messages.at(-1).revision, 1);
  p.collapse();
  assert.notEqual(p.nodes.get('goals').children[0], displayed);
  p.key(']');
  assert.equal(p.messages.at(-1).type, 'step');
  assert.equal(p.messages.at(-1).revision, 2);
  p.contextSend();
  assert.equal(p.messages.at(-1).revision, 2);
});

test('the Goals page shows every member of a named fact bundle once, with the assumption it also is', () => {
  const p = page();
  const theorem = text => ({ proposition: { text, spans: [] }, grade: { label: 'I', world: 'I' } });
  const current = { ...snapshot('Conclusion'), goals: [{ variables: [], grade: 'I',
    assumptions: [{ name: 'laws(1)', proposition: { text: 'a', spans: [] } }], conclusion: { text: 'Conclusion', spans: [] } }],
    context: { goalFree: false, localParameters: [], current: [theorem('a')], chained: [],
      calculation: { kind: 'empty', theorems: [] }, facts: [{ name: 'laws', theorems: [theorem('a'), theorem('b')] }],
      cases: [], deferredGoals: [], abbreviations: [], enclosingClaim: null } };
  p.update(current, 1);
  const shown = p.text(p.nodes.get('goals'));
  assert.match(shown, /laws\(1\)/);
  assert.match(shown, /laws\(2\)/);
  assert.equal(shown.match(/laws\(1\)/g).length, 1, 'the assumption and the bundle member are one row');
  assert.match(shown, /this/, 'the current fact is marked on the row it already has');
});

test('a notepad\'s facts are listed although it has no goal, and an unnamed current fact is called this once', () => {
  const p = page();
  const theorem = text => ({ proposition: { text, spans: [] }, grade: { label: 'I', world: 'I' } });
  const notepad = { ...snapshot('Notepad'), goals: [],
    context: { goalFree: true, localParameters: [], current: [theorem('0 < ε')], chained: [theorem('0 < δ')],
      calculation: { kind: 'empty', theorems: [] }, facts: [{ name: 'bound', theorems: [theorem('δ ≤ 1')] }],
      cases: [], deferredGoals: [], abbreviations: [], enclosingClaim: null } };
  p.update(notepad, 1);
  const shown = p.text(p.nodes.get('goals'));
  for (const text of ['0 < ε', '0 < δ', 'bound', 'δ ≤ 1', 'chained']) assert.ok(shown.includes(text), text);
  assert.equal(shown.match(/\bthis\b/g).length, 1, 'the current fact is named this, not also marked so');
});

test('a term\'s parenthesised parts are nested groups, which keep the text and the names in them', () => {
  const p = page();
  const text = 'p ∧ (q x ∨ (r ⟶ s))';
  const value = { ...snapshot('Claim') };
  value.goals[0].conclusion = { text, spans: [{ start: 7, end: 8, token: 'variable', type: 'α' }] };
  p.update(value, 1);
  const judgement = p.nodes.get('goals').querySelector('.judgement');
  const term = judgement.querySelector('.term');
  const flat = node => typeof node === 'string' ? node : node.children.map(flat).join('') || node.textContent || '';
  assert.equal(flat(term), text);
  const groups = term.querySelectorAll('.group');
  assert.deepEqual(groups.map(flat), ['(q x ∨ (r ⟶ s))', '(r ⟶ s)']);
  assert.ok(groups[0].contains(groups[1]));
  assert.equal(groups[0].querySelector('.tok').dataset.type, 'α', 'a name inside a group keeps its span');
  assert.match(p.text(judgement), /@\s+I/, 'the goal shows its grade allowance as a graded judgement does');
});

test('every row of the context beyond the facts lies in a fact list, so that it shares the list\'s columns', () => {
  const p = page();
  const theorem = text => ({ proposition: { text, spans: [] }, grade: { label: 'I', world: 'I' } });
  const current = { ...snapshot('Claim'), context: { goalFree: false, localParameters: [{ name: 'x', type: { text: 'ℕ', spans: [] } }],
    current: [], chained: [], calculation: { kind: 'relation', theorems: [theorem('a = b'), theorem('b = c')] }, facts: [],
    cases: ['Zero', 'Suc'], deferredGoals: [2], abbreviations: [{ name: '?n', term: { text: 'x', spans: [] } }], enclosingClaim: null } };
  p.update(current, 1);
  const disclosures = p.nodes.get('goals').querySelectorAll('details.disclosure');
  assert.deepEqual(disclosures.map(box => p.text(box.querySelector('summary')).trim()),
    ['Calculation · 2 steps', 'Pending cases · Zero, Suc', 'Deferred obligations · goal 2', 'Scope · 1 parameter, 1 abbreviation']);
  for (const box of disclosures) {
    const rows = box.querySelectorAll('.fact');
    assert.ok(rows.length > 0);
    for (const line of rows) assert.ok(line.parentElement.classList.contains('facts'), p.text(line));
  }
});

test('the Goals page marks what the previous observation lacked and counts it in the header', () => {
  const p = page();
  const before = { ...snapshot('p'), goals: [{ grade: 'I', conclusion: { text: 'p', spans: [] },
    assumptions: [{ name: 'h', proposition: { text: 'q', spans: [] } }] }] };
  const after = { ...snapshot('p ∧ q'), goals: [{ grade: 'I', conclusion: { text: 'p ∧ q', spans: [] },
    assumptions: [{ name: 'h', proposition: { text: 'q', spans: [] } }, { name: 'k', proposition: { text: 'r', spans: [] } }] }] };
  p.update(after, 2, before);
  const shown = p.text(p.nodes.get('goals'));
  assert.match(shown, /2 changed/);
  assert.equal(shown.match(/\bnew\b/g).length, 2, 'the new assumption and the new conclusion are marked');
});

test('a tooltip stays open while its own text is scrolled, and closes when the page is', () => {
  const p = page();
  const value = snapshot('Alias');
  value.goals[0].conclusion = { text: 'continuation nat', spans: [{ start: 0, end: 12,
    token: 'type', entity: { kind: 'type', name: 'Example.continuation' }, expansion: '(nat → prop) → prop' }] };
  p.update(value, 1);
  const find = node => node && typeof node === 'object' && (node.dataset?.expansion ? node
    : node.children?.map(find).find(Boolean));
  const alias = find(p.nodes.get('goals'));
  alias.closest = () => alias;
  alias.getBoundingClientRect = () => ({ left: 0, bottom: 0 });
  const tooltip = p.nodes.get('tooltip');
  tooltip.getBoundingClientRect = () => ({ width: 100, height: 20 });
  p.document.emit('mouseover', { target: alias });
  assert.equal(tooltip.hidden, false);
  p.window.emit('scroll', { target: tooltip });
  assert.equal(tooltip.hidden, false);
  p.window.emit('scroll', { target: p.nodes.get('goals') });
  assert.equal(tooltip.hidden, true);
});

test('a printed alias keeps its occurrence expansion when declaration documentation arrives', t => {
  // The page reads its timers when it is made, so they are faked first.
  t.mock.timers.enable({ apis: ['setTimeout'] });
  const p = page();
  const value = snapshot('Alias');
  value.goals[0].conclusion = { text: 'continuation nat', spans: [{ start: 0, end: 12,
    token: 'type', entity: { kind: 'type', name: 'Example.continuation' }, expansion: '(nat → prop) → prop' }] };
  p.update(value, 1);
  const find = node => node && typeof node === 'object' && (node.dataset?.expansion ? node
    : node.children?.map(find).find(Boolean));
  const alias = find(p.nodes.get('goals'));
  assert.ok(alias, 'printed alias span carries its expansion');
  alias.closest = () => alias;
  alias.getBoundingClientRect = () => ({ left: 0, bottom: 0 });
  const tooltip = p.nodes.get('tooltip');
  tooltip.getBoundingClientRect = () => ({ width: 100, height: 20 });
  p.document.emit('mouseover', { target: alias });
  const expands = /Expands to\s+\(\s*nat → prop\s*\)\s+→ prop/;
  assert.match(p.text(tooltip), expands);
  assert.match(p.text(tooltip), /continuation\s+type in Example/, 'the name is shown at once');
  assert.equal(p.messages.find(message => message.type === 'documentation'), undefined,
    'documentation is not asked for at once');
  t.mock.timers.tick(300);
  const request = p.messages.find(message => message.type === 'documentation');
  assert.ok(request);
  p.documentation({ type: 'documentation', id: request.id, html: {
    signature: { lines: ['alias Example.continuation α = (α → prop) → prop'], expansion: '(α → prop) → prop' },
    text: 'Continuations into propositions.' } });
  // The documentation joins the signature rather than replacing it, and the alias's own expansion is kept.
  assert.match(p.text(tooltip), /continuation\s+type in Example/);
  assert.match(p.text(tooltip), /alias Example\.continuation α/);
  assert.match(p.text(tooltip), /Continuations into propositions/);
  assert.match(p.text(tooltip), expands);
  assert.doesNotMatch(p.text(tooltip), /Expands to\s+\(\s*α/, 'the declaration\'s general expansion is not repeated');
});

test('a constant\'s documentation sets its type as a term, under its short name and above its namespace', t => {
  t.mock.timers.enable({ apis: ['setTimeout'] });
  const p = page();
  const value = snapshot('Lifted');
  value.goals[0].conclusion = { text: 'lift b', spans: [{ start: 0, end: 4, token: 'function',
    entity: { kind: 'constant', name: 'Data.Boolean.Basic.lift' } }] };
  p.update(value, 1);
  const find = node => node && typeof node === 'object' && (node.dataset?.name ? node : node.children?.map(find).find(Boolean));
  const lift = find(p.nodes.get('goals'));
  lift.getBoundingClientRect = () => ({ left: 0, top: 0, bottom: 0 });
  p.document.emit('mouseover', { target: lift });
  t.mock.timers.tick(300);
  const request = p.messages.find(message => message.type === 'documentation');
  p.documentation({ type: 'documentation', id: request.id, html: { signature: { type: 'bool → prop' }, text: 'Lifts a truth value.' } });
  const tooltip = p.nodes.get('tooltip');
  const head = tooltip.querySelector('.signature');
  assert.match(p.text(head), /^lift\s+:\s+bool\s+→\s+prop$/);
  assert.deepEqual(head.querySelectorAll('.tok-type').map(type => type.textContent), ['bool', 'prop']);
  assert.equal(p.text(tooltip.querySelector('.namespace')), 'constant in Data.Boolean.Basic');
});

test('documentation code the server parsed is set as terms, in step with the code it did not see', t => {
  t.mock.timers.enable({ apis: ['setTimeout'] });
  const p = page();
  const value = snapshot('Lifted');
  value.goals[0].conclusion = { text: 'lift b', spans: [{ start: 0, end: 4, token: 'function',
    entity: { kind: 'constant', name: 'A.lift' } }] };
  p.update(value, 1);
  const find = node => node && typeof node === 'object' && (node.dataset?.name ? node : node.children?.map(find).find(Boolean));
  const lift = find(p.nodes.get('goals'));
  lift.getBoundingClientRect = () => ({ left: 0, top: 0, bottom: 0 });
  p.document.emit('mouseover', { target: lift });
  t.mock.timers.tick(300);
  const request = p.messages.find(message => message.type === 'documentation');
  const f = { start: 0, end: 1, token: 'function', entity: { kind: 'constant', name: 'A.f' } };
  const x = { start: 2, end: 3, token: 'variable', type: 'nat' };
  // `a k` is maths shown as its source, which the server never saw as code; the fenced `b` is not inline.
  p.documentation({ type: 'documentation', id: request.id, html: { signature: { type: 'bool → prop' },
    html: '<p>Lifts <code>b</code> as <a href="graded-entity:constant/A.f"><code>f x</code></a> does, unlike '
      + '<code>lift (</code>, by <code>a k</code> and <code>f x</code>.</p><pre><code>b</code></pre>',
    codeSpans: [{ text: 'b', spans: [{ start: 0, end: 1, token: 'variable', type: 'bool' }] },
      { text: 'f x', spans: [f, x] }, null, { text: 'f x', spans: [f, x] }] } });
  const codes = [...p.nodes.get('tooltip').querySelector('.documentation').querySelectorAll('code')];
  assert.deepEqual(codes.map(code => [p.text(code).replace(/\s+/g, ''), !!code.querySelector('.term')]),
    [['b', true], ['fx', true], ['lift(', false], ['ak', false], ['fx', true], ['b', false]]);
  assert.equal(codes[0].querySelector('.tok-variable').dataset.type, 'bool');
  // A linked term's names follow the link rather than declarations of their own.
  const link = codes[1].closest('.doc-link');
  assert.equal(link.dataset.name, 'A.f');
  assert.deepEqual([...link.querySelectorAll('.tok')].map(token => [token.className, token.dataset.kind]),
    [['tok tok-function', undefined], ['tok tok-variable', undefined]]);
  assert.equal(codes[4].querySelector('.tok-function').dataset.name, 'A.f');
});

test('while its theory is checked again, the cursor\'s state stays shown, marked as waiting, rather than vanishing', () => {
  const view = new GoalsView({}, {}, () => {}, error => { throw error; });
  view.update(snapshot('Claim'));
  view.invalidate(uri => uri === 'file:///Claim.grd');
  view.update({ ...snapshot('Claim'), version: 2, state: 'checking', goals: [] });
  const shown = view.state().current;
  assert.equal(shown.goals[0].conclusion.text, 'Claim');
  assert.deepEqual([shown.stale, shown.waiting], [true, 'checking']);
  view.update({ ...snapshot('Other'), state: 'pending', goals: [] });
  assert.equal(view.state().current.goals.length, 0, 'another theory\'s state is not kept');
  view.update(snapshot('Claim'));
  view.update({ ...snapshot('Claim'), version: 2, state: 'checked', goals: [] });
  assert.equal(view.state().current.goals.length, 0, 'a finished check replaces the state');
});

test('a failure is a card: its message in prose, its method and place as links', () => {
  const p = page();
  const failed = { ...snapshot('Claim'), state: 'failed', phase: 'failed', observation: 0,
    observations: [{ id: 0, phase: 'failed', goalCount: 1 }],
    diagnostic: { code: 'proof.failed', message: 'blast: grade C exceeds the goal\'s grade I\n  Goal 1: p',
      range: { start: { line: 39, character: 3 }, end: { line: 39, character: 8 } } } };
  p.update(failed, 1);
  const card = p.nodes.get('goals').querySelector('.failure');
  assert.match(p.text(card), /The step failed/);
  assert.match(p.text(card.querySelector('.outcome-detail')), /blast\s*: grade C exceeds/);
  card.querySelector('.method').click();
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).kind, p.messages.at(-1).name], ['entity', 'method', 'blast']);
  const place = card.querySelector('.place');
  assert.equal(p.text(place), 'Claim.grd:40:4');
  place.click();
  assert.deepEqual([p.messages.at(-1).type, p.messages.at(-1).line, p.messages.at(-1).character], ['location', 39, 3]);
  assert.match(p.text(card.querySelector('pre')), /Goal 1: p/, 'the lines after the first are kept as printed');
  assert.match(p.text(p.nodes.get('goals')), /⊢\s+Claim/, 'the goal left is shown as a goal');
});
