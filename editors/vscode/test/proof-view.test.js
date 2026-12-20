'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const { isCurrent, render } = require('../proof-view');

const term = text => ({ text, spans: [] });

const expected = { uri: 'file:///Example.grd', version: 4, sequence: 7 };

test('source versions and cursor requests jointly guard replies', () => {
  assert.equal(isCurrent(expected, expected, 7), true);
  assert.equal(isCurrent({ ...expected, version: 3 }, expected, 7), false);
  assert.equal(isCurrent({ ...expected, uri: 'file:///Other.grd' }, expected, 7), false);
  assert.equal(isCurrent(expected, expected, 8), false);
});

test('unfinished proofs show assumptions and bounds without claiming success', () => {
  const text = render({ state: 'failed', version: 4, message: 'unsolved goals', goals: [{
    variables: [{ name: 'p', type: term('prop') }], assumptions: [{ name: 'premise', proposition: term('p') }],
    conclusion: term('p ∧ p'), grade: 'I'
  }] });
  assert.match(text, /^Failed\n/);
  assert.match(text, /premise : p/);
  assert.match(text, /⊢ p ∧ p @ I/);
  assert.doesNotMatch(text, /Checked|version/);
});

test('the open locale\'s facts are counted, not listed', () => {
  const text = render({ state: 'failed', version: 4, message: 'unsolved goals', goals: [{
    variables: [], assumptions: [], localeFacts: 3, conclusion: term('p'), grade: 'I'
  }] });
  assert.match(text, /3 facts of the open locale are held but not listed/);
});

test('pending checks are distinguished from completed proofs', () => {
  assert.match(render({ state: 'pending', version: 2, goals: [] }), /No proof state is available/);
  assert.match(render({ state: 'checked', version: 2, goals: [] }), /No open goals/);
});

test('structured proof text explains supplied facts and pending export without claiming completion', () => {
  const fact = {proposition: term('p = r'), grade: {label: 'I'}};
  const context = {variables: [], localParameters: [{name: 'x', type: term('α')}], facts: [],
    current: [], chained: [fact], calculation: {kind: 'empty', theorems: []}, cases: ['Suc', 'Zero'], enclosingClaim: term('∀x. P x'),
    deferredGoals: [2], abbreviations: [{name: '?value', term: term('x')}]};
  const text = render({state: 'failed', version: 1, goals: [], context});
  assert.match(text, /Chained facts\n  p = r \[I\]/);
  assert.match(text, /Local parameters\n  x : α/);
  assert.match(text, /Pending cases\n  goal 1: Suc\n  goal 2: Zero/);
  assert.match(text, /Enclosing claim\n  ∀x. P x/);
  assert.match(text, /Deferred obligations\n  goal 2/);
  assert.match(text, /Term abbreviations\n  \?value = x/);
  assert.doesNotMatch(text, /Kernel.checked/);
  const scratch = render({state: 'checked', version: 1, goals: [], context: {...context, goalFree: true, enclosingClaim: null}});
  assert.match(scratch, /Notepad context/);
  assert.match(scratch, /no goal, and its facts are not published/);
  assert.doesNotMatch(scratch, /Enclosing claim/);
});

test('the text view lists named fact bundles with their members and grades', () => {
  const fact = proposition => ({proposition: term(proposition), grade: {label: 'I'}});
  const context = {variables: [], localParameters: [], current: [], chained: [], calculation: {kind: 'empty', theorems: []},
    cases: [], enclosingClaim: null, facts: [{name: 'step.IH', theorems: [fact('P k')]}, {name: 'laws', theorems: [fact('a'), fact('b')]}]};
  const text = render({state: 'checked', version: 1, goals: [], context});
  assert.match(text, /Named facts\n  step.IH: P k \[I\]\n  laws\(1\): a \[I\]\n  laws\(2\): b \[I\]/);
});
