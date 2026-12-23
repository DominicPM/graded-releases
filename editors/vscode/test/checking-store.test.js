'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { CheckingStore, encode, decode } = require('../checking-store');

const saved = { theories: {
  'file:///a': { state: 'checked', imports: [], checker: 'c1', stamp: '1:2' },
  'file:///b': { state: 'outdated', imports: ['file:///a'], checker: 'c1', stamp: '3:4', verdict: 'failed', changed: 'file:///a' },
  'file:///c': { state: 'outdated', imports: ['file:///a', 'file:///b'], checker: 'c2', stamp: '5:6', verdict: 'checked', changed: undefined } },
documents: { 'file:///a': { digest: 'd', state: 'checked', commands: [] } } };

test('saved states come back as they were, with each URI written once', () => {
  const encoded = encode(saved);
  assert.deepEqual(decode(JSON.parse(JSON.stringify(encoded))), saved);
  assert.equal(encoded.uris.length, 3);
  assert.equal(encoded.checkers.length, 2);
});

test('a file in another format, or not JSON, is no saved state, and a missing one is unremarkable', async () => {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-store-'));
  const warnings = [];
  const store = new CheckingStore(directory, line => warnings.push(line));
  assert.equal(await store.load(), undefined);
  assert.deepEqual(warnings, []);
  fs.writeFileSync(store.file, JSON.stringify({ format: 0 }));
  assert.equal(await store.load(), undefined);
  fs.writeFileSync(store.file, '{');
  assert.equal(await store.load(), undefined);
  assert.equal(warnings.length, 1);
  await store.save(saved);
  assert.deepEqual(await store.load(), saved);
  assert.deepEqual(fs.readdirSync(directory), ['checking.json']);
  fs.rmSync(directory, { recursive: true });
});
