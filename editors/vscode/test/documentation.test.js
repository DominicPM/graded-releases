'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const { EventEmitter } = require('node:events');
const { createDocumentation } = require('../documentation');

const vscode = {
  window: { activeColorTheme: { kind: 2 } },
  workspace: { getConfiguration: () => ({ get: (_key, fallback) => fallback }) },
  MarkdownString: class { constructor(value) { this.value = value; } }
};
const document = { uri: { toString: () => 'file:///A.grd' } };
const position = { line: 0, character: 0 };
const formula = tex => ({ value: `![t](graded-math:inline,${encodeURIComponent(tex)})` });

/** A typesetting thread the test controls: its messages are kept, and it answers when told to. */
function fakeThreads() {
  const threads = [];
  const createWorker = () => {
    const thread = Object.assign(new EventEmitter(), { posted: [], terminated: false, unref() {},
      postMessage(message) { this.posted.push(message); }, terminate() { this.terminated = true; return Promise.resolve(); },
      answer(index, uri) { this.emit('message', { id: this.posted[index].id, uri }); } });
    threads.push(thread);
    return thread;
  };
  return { threads, createWorker };
}

test('mathematics is typeset on a thread started with the first formula, not with the extension', async () => {
  const { threads, createWorker } = fakeThreads();
  const warnings = [];
  const documentation = createDocumentation(vscode, line => warnings.push(line), () => '#000000', createWorker);
  assert.equal(threads.length, 0);
  const shown = documentation.markdown(formula('x^2'), document, position);
  await new Promise(resolve => setImmediate(resolve));
  assert.equal(threads.length, 1);
  assert.deepEqual(threads[0].posted.map(({ tex, display, colour }) => [tex, display, colour]), [['x^2', false, '#000000']]);
  threads[0].answer(0, 'data:image/svg+xml;base64,AAAA');
  assert.equal((await shown).value, '![inline mathematics: x^2](data:image/svg+xml;base64,AAAA)');
  // The same formula again is neither sent nor waited for.
  assert.equal((await documentation.markdown(formula('x^2'), document, position)).value, '![inline mathematics: x^2](data:image/svg+xml;base64,AAAA)');
  assert.equal(threads[0].posted.length, 1);
  documentation.dispose();
  assert.equal(threads[0].terminated, true);
  assert.deepEqual(warnings, []);
});

test('preparing starts the thread before any formula needs it', () => {
  const { threads, createWorker } = fakeThreads();
  const documentation = createDocumentation(vscode, () => {}, () => undefined, createWorker);
  documentation.prepare();
  documentation.prepare();
  assert.equal(threads.length, 1);
  documentation.dispose();
});

test('a formula in flight twice is sent once', async () => {
  const { threads, createWorker } = fakeThreads();
  const documentation = createDocumentation(vscode, () => {}, () => undefined, createWorker);
  const both = Promise.all([documentation.markdown(formula('y'), document, position), documentation.markdown(formula('y'), document, position)]);
  await new Promise(resolve => setImmediate(resolve));
  assert.equal(threads[0].posted.length, 1);
  threads[0].answer(0, 'data:z');
  assert.deepEqual((await both).map(markdown => markdown.value), ['![inline mathematics: y](data:z)', '![inline mathematics: y](data:z)']);
  documentation.dispose();
});

test('a thread that fails leaves the TeX as code, says so once, and a later formula starts a new thread', async () => {
  const { threads, createWorker } = fakeThreads();
  const warnings = [];
  const documentation = createDocumentation(vscode, line => warnings.push(line), () => undefined, createWorker);
  const shown = documentation.markdown(formula('a+b'), document, position);
  await new Promise(resolve => setImmediate(resolve));
  threads[0].emit('error', new Error('out of memory'));
  threads[0].emit('exit', 1);
  assert.equal((await shown).value, '`a+b`');
  assert.equal(warnings.length, 1);
  assert.match(warnings[0], /out of memory/);
  const later = documentation.markdown(formula('a+b'), document, position);
  await new Promise(resolve => setImmediate(resolve));
  assert.equal(threads.length, 2);
  threads[1].answer(0, 'data:ok');
  assert.equal((await later).value, '![inline mathematics: a+b](data:ok)');
  documentation.dispose();
});

test('disposing answers what is still owed with the TeX as code, without a warning', async () => {
  const { threads, createWorker } = fakeThreads();
  const warnings = [];
  const documentation = createDocumentation(vscode, line => warnings.push(line), () => undefined, createWorker);
  const shown = documentation.markdown(formula('c'), document, position);
  await new Promise(resolve => setImmediate(resolve));
  documentation.dispose();
  threads[0].emit('exit', 1);
  assert.equal((await shown).value, '`c`');
  assert.deepEqual(warnings, []);
  assert.equal((await documentation.markdown(formula('d'), document, position)).value, '`d`');
  assert.equal(threads.length, 1);
});
