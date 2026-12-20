'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { validTerm, validReply, sameSnapshot, moveAnchor, difference, cite, presentation } = require('../proof-model');

const term = text => ({ text, spans: [] });

test('the presentation lists each fact of the focused goal once, with the roles it plays', () => {
  const fact = (text, label = 'I') => ({ proposition: term(text), grade: { label, world: 0 } });
  const context = { goalFree: false, variables: [], localParameters: [{ name: 'f', type: term('ℕ → α') }],
    current: [fact('x · y = y · x')], chained: [fact('x · y = y · x')],
    calculation: { kind: 'relation', theorems: [fact('a = b'), fact('b = c')] },
    facts: [{ name: 'commute', theorems: [fact('x · y = y · x')] }, { name: 'laws', theorems: [fact('p'), fact('q', 'C')] }],
    cases: ['Nil', null], deferredGoals: [2], abbreviations: [{ name: '?thesis', term: term('a = c') }], enclosingClaim: term('a = c') };
  const reply = { uri: 'file:///A.grd', version: 1, generation: 1, state: 'checked', context,
    goals: [{ grade: 'I', conclusion: term('a = c'),
      variables: [{ name: 'x', type: term('α') }, { name: 'y', type: term('α') }, { name: 'n', type: term('ℕ') }],
      assumptions: [{ name: 'commute', proposition: term('x · y = y · x') }, { name: 'laws(1)', proposition: term('p') }] },
    { grade: 'I', conclusion: term('p'), assumptions: [{ name: 'commute', proposition: term('x · y = y · x') }] }] };
  const model = presentation(reply);
  const [focused, other] = model.goals;
  assert.deepEqual(focused.facts.map(row => [row.name, row.proposition.text, row.marks]),
    [['commute', 'x · y = y · x', ['this', 'chained']], ['laws(1)', 'p', []], ['laws(2)', 'q', []]]);
  assert.equal(focused.facts[2].grade.label, 'C');
  assert.deepEqual(focused.variables.map(group => [group.names, group.type.text]), [[['x', 'y'], 'α'], [['n'], 'ℕ']]);
  assert.deepEqual(other.facts.map(row => row.name), ['commute']);
  assert.equal(model.calculation.steps.length, 2);
  assert.deepEqual(model.cases, [{ goal: 1, name: 'Nil' }]);
  assert.deepEqual(model.deferred, [2]);
  assert.equal(model.scope.claim, undefined, 'a claim equal to the conclusion is not repeated');
  assert.equal(model.scope.abbreviations.length, 1);
});

test('the presentation names an unnamed current fact this and marks what the previous observation lacked', () => {
  const fact = text => ({ proposition: term(text), grade: { label: 'I', world: 0 } });
  const context = { goalFree: false, variables: [], localParameters: [], current: [fact('r')], chained: [],
    calculation: { kind: 'empty', theorems: [] }, facts: [], cases: [], enclosingClaim: null };
  const goal = assumptions => ({ grade: 'I', conclusion: term('s'), variables: [], assumptions });
  const before = { uri: 'file:///A.grd', version: 1, generation: 1, state: 'checked', goals: [goal([{ name: 'h', proposition: term('q') }])] };
  const after = { ...before, context, goals: [goal([{ name: 'h', proposition: term('q') }, { name: 'k', proposition: term('t') }])] };
  const model = presentation(after, before);
  assert.deepEqual(model.goals[0].facts.map(row => [row.name, row.fresh]), [['h', false], ['k', true], ['this', true]]);
  assert.equal(model.goals[0].fresh, false);
  assert.equal(model.changed, 2);
  assert.equal(presentation(after).changed, 0, 'without a previous observation nothing is new');
});

test('dependency generations and server sessions distinguish identical text versions', () => {
  const state = { uri: 'file:///Example.grd', version: 2, generation: 3, session: 1, observation: 4, state: 'failed', goals: [],
    proofRange: {start: {line: 3, character: 0}, end: {line: 6, character: 0}} };
  assert.ok(validReply(state));
  assert.ok(sameSnapshot(state, { ...state }));
  for (const field of ['version', 'generation', 'session', 'observation']) assert.equal(sameSnapshot(state, { ...state, [field]: state[field] + 1 }), false);
  assert.equal(validReply({ ...state, generation: undefined }), false);
  assert.equal(validReply({ ...state, goals: [{}] }), false);
});

test('observations are identified within their enclosing proof, independently of cursor position', () => {
  const state = { uri: 'file:///Example.grd', version: 1, generation: 1, session: 1, observation: 0,
    proofRange: {start: {line: 3, character: 0}, end: {line: 6, character: 0}}, position: {line: 4, character: 1} };
  assert.ok(sameSnapshot(state, { ...state, position: {line: 5, character: 2}, proofRange: structuredClone(state.proofRange) }));
  assert.equal(sameSnapshot(state, { ...state, proofRange: {start: {line: 9, character: 0}, end: {line: 12, character: 0}} }), false);
  assert.equal(sameSnapshot(state, { ...state, proofRange: undefined }), false);
  assert.equal(sameSnapshot({ ...state, observation: undefined }, { ...state, observation: undefined }), false);
});

test('a file name that is not valid percent-encoding is cited as written', () => {
  assert.equal(cite('file:///work/100%.grd', { line: 0, character: 0 }), '100%.grd:1:1');
});

test('outside a proof, a state is identified by its place', () => {
  const state = { uri: 'file:///Example.grd', version: 1, generation: 1, session: 1, position: {line: 4, character: 1} };
  assert.ok(sameSnapshot(state, { ...state, position: {line: 4, character: 1} }));
  assert.equal(sameSnapshot(state, { ...state, position: {line: 5, character: 1} }), false);
  assert.equal(sameSnapshot(state, { ...state, generation: 2 }), false);
});

test('tracked anchors handle simultaneous UTF-16 edits and invalidate overwritten text', () => {
  const at = { line: 3, character: 5 };
  assert.deepEqual(moveAnchor(at, [{ range: { start: {line: 0, character: 0}, end: {line: 0, character: 0} }, text: '😀\n' }]), {line: 4, character: 5});
  assert.deepEqual(moveAnchor(at, [{ range: { start: {line: 3, character: 0}, end: {line: 3, character: 2} }, text: '😀x' }]), {line: 3, character: 6});
  assert.equal(moveAnchor(at, [{ range: { start: {line: 3, character: 0}, end: {line: 4, character: 0} }, text: '' }]), undefined);
  assert.deepEqual(moveAnchor(at, [
    { range: { start: {line: 0, character: 0}, end: {line: 0, character: 0} }, text: '\n' },
    { range: { start: {line: 2, character: 0}, end: {line: 2, character: 0} }, text: '\n' }
  ]), {line: 5, character: 5});
  assert.deepEqual(moveAnchor(at, [
    { range: { start: {line: 3, character: 0}, end: {line: 3, character: 0} }, text: '😀' },
    { range: { start: {line: 3, character: 2}, end: {line: 3, character: 2} }, text: 'x' }
  ]), {line: 3, character: 8});
  assert.deepEqual(moveAnchor(at, [
    { range: { start: {line: 3, character: 0}, end: {line: 3, character: 0} }, text: '😀' },
    { range: { start: {line: 3, character: 2}, end: {line: 3, character: 2} }, text: '\n' }
  ]), {line: 4, character: 3});
});

test('context comparison detects grade, assumption and conclusion changes', () => {
  const before = {goals: [{grade:'I', conclusion:term('p'), assumptions:[{name:'h',proposition:term('q')}]}]};
  const after = {goals: [{grade:'C', conclusion:term('q'), assumptions:[{name:'h',proposition:term('q')}]}]};
  const diff = difference(before, after);
  assert.deepEqual(diff.removed.map(entry => entry.line), ['Goal 1: ⊢ p', 'Goal 1: allowance I']);
  assert.deepEqual(diff.added.map(entry => entry.line), ['Goal 1: ⊢ q', 'Goal 1: allowance C']);
});

test('context-only changes are compared and malformed context data is rejected', () => {
  const fact = {proposition: term('p'), grade: {label: 'I'}};
  const context = {variables: [], localParameters: [], facts: [], current: [fact], chained: [],
    calculation: {kind: 'empty', theorems: []}, cases: [], enclosingClaim: null};
  const reply = {uri: 'file:///A.grd', version: 1, generation: 1, state: 'failed', goals: [], context};
  assert.ok(validReply(reply));
  assert.ok(validReply({...reply, context: {...context, goalFree: true}}));
  assert.equal(validReply({...reply, context: {...context, goalFree: 'yes'}}), false);
  assert.equal(validReply({...reply, context: {...context, current: [null]}}), false);
  const after = {...reply, context: {...context, chained: [fact]}};
  assert.deepEqual(difference(reply, after).added.map(entry => entry.line), ['Chained facts: p [I]']);
  const deferred = {...reply, context: {...context, cases: [null, null], deferredGoals: [2],
    abbreviations: [{name: '?value', term: term('Zero')}]}};
  assert.ok(validReply(deferred));
  for (const indices of [[0], [3], [1.5], [2, 2], null]) {
    assert.equal(validReply({...deferred, context: {...deferred.context, deferredGoals: indices}}), false);
  }
  assert.equal(validReply({...deferred, context: {...deferred.context, abbreviations: [{}]}}), false);
  assert.deepEqual(difference(reply, deferred).added.map(entry => entry.line), ['Deferred obligations: goal 2', 'Term abbreviations: ?value = Zero']);
});

test('comparison covers named facts, local parameters and the enclosing claim', () => {
  const fact = proposition => ({proposition: term(proposition), grade: {label: 'I'}});
  const context = {variables: [], localParameters: [], facts: [], current: [], chained: [],
    calculation: {kind: 'empty', theorems: []}, cases: [], enclosingClaim: null};
  const reply = {uri: 'file:///A.grd', version: 1, generation: 1, state: 'checked', goals: [], context};
  for (const [change, line] of [
    [{facts: [{name: 'h', theorems: [fact('p')]}]}, 'Named facts: h: p [I]'],
    [{localParameters: [{name: 'x', type: term('nat')}]}, 'Local parameters: x : nat'],
    [{enclosingClaim: term('p ⇒ q')}, 'Enclosing claim: p ⇒ q']
  ]) {
    const after = {...reply, context: {...context, ...change}};
    assert.ok(validReply(after));
    const lines = ({ removed, added }) => ({ removed: removed.map(entry => entry.line), added: added.map(entry => entry.line) });
    assert.deepEqual(lines(difference(reply, after)), {removed: [], added: [line]});
    assert.deepEqual(lines(difference(after, reply)), {removed: [line], added: []});
  }
  const bundles = {...reply, context: {...context, facts: [{name: 'h', theorems: [fact('p'), fact('q')]}]}};
  assert.deepEqual(difference(reply, bundles).added.map(entry => entry.line), ['Named facts: h(1): p [I]', 'Named facts: h(2): q [I]']);
});

test('locations are cited as the server cites them', () => {
  assert.equal(cite('file:///work/My%20Theory.grd', {line: 4, character: 0}), 'My Theory.grd:5:1');
  assert.equal(cite('file:///work/Test.grd', {line: 0, character: 9}), 'Test.grd:1:10');
});

test('a term\'s spans lie within its text and name what they show', () => {
  const text = '∀(n : ℕ). 𝒫 n';
  assert.ok(validTerm({ text, spans: [{ start: 0, end: 1, token: 'operator', entity: { kind: 'notation', name: 'Foundation.universal' } },
    { start: 10, end: 12, token: 'function', entity: { kind: 'constant', name: 'Sets.powerset' } }, { start: 13, end: 14, token: 'variable', type: 'ℕ' }] }));
  // Offsets count UTF-16 code units, as JavaScript strings do: 𝒫 takes two.
  assert.equal(text.slice(10, 12), '𝒫');
  for (const span of [{ start: 3, end: 2, token: 'variable' }, { start: 0, end: 99, token: 'variable' }, { start: 0, end: 1 },
    { start: 0, end: 1, token: 'function', entity: { kind: 'constant' } }]) {
    assert.equal(validTerm({ text, spans: [span] }), false, JSON.stringify(span));
  }
  assert.equal(validTerm('plain text'), false);
});
