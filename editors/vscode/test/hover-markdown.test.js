'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const { rewrite, code, declaration } = require('../hover-markdown');

const recorded = () => {
  const calls = [];
  return { calls, maths: (tex, display) => { calls.push([tex, display]); return `data:${display ? 'D' : 'I'}`; },
    link: (kind, name) => `command:open?${kind}:${name}` };
};

test('mathematics markers become images, keeping the formula as alternative text, and references become links', async () => {
  const handlers = recorded();
  const value = 'See [`flip`](graded:constant/Example.flip), ![x^2](graded-math:inline,x%5E2) and\n'
    + '![\\\\sum](graded-math:display,%5Csum%20x).';
  assert.equal(await rewrite(value, handlers),
    'See [`flip`](command:open?constant:Example.flip), ![inline mathematics: x^2](data:I) and\n'
    + '![display mathematics: \\\\sum x](data:D).');
  assert.deepEqual(handlers.calls, [['x^2', false], ['\\sum x', true]]);
});

test('text that is not a marker is left alone', async () => {
  const handlers = recorded();
  const value = 'Costs `$x$`, [site](https://example.org) and ![picture](https://example.org/p.png).';
  assert.equal(await rewrite(value, handlers), value);
  assert.deepEqual(handlers.calls, []);
});

test('TeX that cannot be typeset is shown as code', async () => {
  assert.equal(await rewrite('![a`b](graded-math:inline,a%60b)', { maths: () => null, link: () => '' }), '``a`b``');
  assert.equal(code('`x'), '`` `x ``');
});

test('an escaped bracket in the alternative text still ends the marker correctly, and the alternative escapes its own', async () => {
  const value = '![\\[a\\]](graded-math:inline,%5Ba%5D)';
  assert.equal(await rewrite(value, { maths: tex => `data:${tex}`, link: () => '' }), '![inline mathematics: \\[a\\]](data:[a])');
});

test('the alternative text of a formula is its source on one line, cut short if long, and may be astral', async () => {
  const maths = () => 'data:x';
  const marker = tex => `![t](graded-math:inline,${encodeURIComponent(tex)})`;
  assert.equal(await rewrite(marker('a\n  b'), { maths, link: () => '' }), '![inline mathematics: a b](data:x)');
  assert.equal(await rewrite(marker('𝜎 ∘ 𝐶'), { maths, link: () => '' }), '![inline mathematics: 𝜎 ∘ 𝐶](data:x)');
  const long = await rewrite(marker('𝐶'.repeat(400)), { maths, link: () => '' });
  assert.equal(long, `![inline mathematics: ${'𝐶'.repeat(299)}…](data:x)`);
});

test('a formula that appears twice is typeset once', async () => {
  const calls = [];
  const marker = '![t](graded-math:inline,x)';
  await rewrite(`${marker} ${marker}`, { maths: tex => { calls.push(tex); return 'data:x'; }, link: () => '' });
  assert.deepEqual(calls, ['x']);
});

test('malformed percent-encoding leaves the marker as written', async () => {
  const value = '[x](graded:fact/%E0%A4%A)';
  assert.equal(await rewrite(value, { maths: () => null, link: () => 'never' }), value);
});

test('a declaration\'s hover is taken apart into what its signature says and its documentation', () => {
  const fenced = (signature, rest = '') => `\`\`\`graded\n${signature}\n\`\`\`${rest && `\n\n---\n\n${rest}`}`;
  assert.deepEqual(declaration(fenced('Data.Boolean.Basic.lift : bool → prop', 'Lifts `True` to `⊤`.'), 'constant', 'Data.Boolean.Basic.lift'),
    { signature: { type: 'bool → prop' }, documentation: 'Lifts `True` to `⊤`.' });
  assert.deepEqual(declaration(fenced('Example.flip : α → α\n// Expands to λx. x'), 'constant', 'Example.flip'),
    { signature: { type: 'α → α', expansion: 'λx. x' }, documentation: '' });
  assert.deepEqual(declaration(fenced('lemma A.b:\n  p  [I]\n  q ∧ r  [C+Dc]'), 'fact', 'A.b').signature,
    { keyword: 'lemma', statements: [{ text: 'p', grade: 'I' }, { text: 'q ∧ r', grade: 'C+Dc' }] });
  assert.deepEqual(declaration(fenced('class Algebra.Group'), 'class', 'Algebra.Group').signature, { keyword: 'class' });
  assert.deepEqual(declaration(fenced('alias A.pred α = α → prop'), 'type', 'A.pred').signature, { lines: ['alias A.pred α = α → prop'] });
  assert.deepEqual(declaration(fenced('notation (infixl 65) x "+" y'), 'notation', 'A.add').signature, { source: 'notation (infixl 65) x "+" y' });
  assert.deepEqual(declaration('Only prose.', 'constant', 'A.c'), { documentation: 'Only prose.' });
});
