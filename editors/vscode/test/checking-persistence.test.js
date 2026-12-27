'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { fileURLToPath } = require('node:url');
const { createCheckingPersistence } = require('../checking-persistence');
const { CheckingModel } = require('../checking-model');

/** A VS Code API with one workspace folder, [directory], and no open documents. */
function vscodeFor(directory) {
  const uri = value => ({ scheme: value.split(':')[0], fsPath: value.startsWith('file:') ? fileURLToPath(value) : value, toString: () => value });
  const folder = { uri: uri(`file://${directory}`) };
  return { Uri: { parse: uri }, workspace: { workspaceFolders: [folder], textDocuments: [], getWorkspaceFolder: () => folder,
    getConfiguration: () => ({ get: (_key, fallback) => fallback }) } };
}

/** A clock and timers that only move when told to. */
function clock() {
  let now = 1000;
  let id = 0;
  const timers = new Map();
  return {
    now: () => now,
    timers: { setTimeout: (callback, delay) => { timers.set(++id, { callback, due: now + delay, delay }); return id; }, clearTimeout: handle => timers.delete(handle) },
    pending: () => [...timers.values()],
    /** Let [milliseconds] pass, running what falls due; resolves once the work those callbacks started has finished. */
    advance(milliseconds) {
      now += milliseconds;
      const started = [];
      for (const [handle, timer] of [...timers]) if (timer.due <= now) { timers.delete(handle); started.push(timer.callback()); }
      return Promise.all(started);
    }
  };
}

function setup() {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-persistence-'));
  const theory = path.join(directory, 'A.grd');
  fs.writeFileSync(theory, 'theory A where\n');
  const model = new CheckingModel();
  const warnings = [];
  const time = clock();
  const persistence = createCheckingPersistence({ vscode: vscodeFor(directory), context: { storageUri: { fsPath: path.join(directory, 'storage') },
    workspaceState: { get: () => undefined } }, output: { warn: line => warnings.push(line) }, model, inFolder: () => () => true,
  timers: time.timers, now: time.now });
  return { directory, theory, model, persistence, time, warnings, uri: `file://${theory}`, file: path.join(directory, 'storage', 'checking.json') };
}

test('progress is saved at least every minute, even while checking never goes quiet', async () => {
  const { directory, model, persistence, time, uri, file } = setup();
  try {
    // A theory is reported every five seconds, as during a long check of a folder.
    for (let second = 0; second < 55; second += 5) {
      model.report([{ uri: `${uri}${second}`, state: 'checked', imports: [] }]);
      await time.advance(5000);
      assert.equal(fs.existsSync(file), false, `nothing is written before the longest wait (${second}s)`);
    }
    // No timer waits longer than the quiet period, nor past the longest wait.
    for (const timer of time.pending()) assert.ok(timer.delay <= 10000);
    model.report([{ uri, state: 'checked', imports: [] }]);
    await time.advance(5000);
    assert.ok(fs.existsSync(file), 'a save fell due once a minute had passed since the first unsaved change');
    persistence.dispose();
  } finally { fs.rmSync(directory, { recursive: true, force: true }); }
});

test('a quiet moment saves sooner than the longest wait', async () => {
  const { directory, model, persistence, time, uri, file } = setup();
  try {
    model.report([{ uri, state: 'checked', imports: [] }]);
    await time.advance(9000);
    assert.equal(fs.existsSync(file), false);
    await time.advance(1000);
    assert.ok(fs.existsSync(file));
    persistence.dispose();
  } finally { fs.rmSync(directory, { recursive: true, force: true }); }
});

test('closing saves what is unsaved, and does so after the last window\'s states are taken up, never over them', async () => {
  const first = setup();
  try {
    first.model.report([{ uri: first.uri, state: 'checked', imports: [] }]);
    await first.persistence.close();
    const saved = fs.readFileSync(first.file, 'utf8');
    assert.match(saved, /A\.grd/);
    // A new window restores from that file asynchronously; closing before it has finished loses nothing.
    const second = createCheckingPersistence({ vscode: vscodeFor(first.directory), context: { storageUri: { fsPath: path.join(first.directory, 'storage') },
      workspaceState: { get: () => undefined } }, output: { warn: () => {} }, model: new CheckingModel(), inFolder: () => () => true,
    timers: first.time.timers, now: first.time.now });
    second.restore();
    await second.close();
    assert.equal(fs.readFileSync(first.file, 'utf8'), saved);
    first.persistence.dispose(); second.dispose();
  } finally { fs.rmSync(first.directory, { recursive: true, force: true }); }
});

test('restoring reads the saved file and the theories\' files without blocking, and keeps their states', async () => {
  const first = setup();
  try {
    first.model.report([{ uri: first.uri, state: 'checked', imports: [] }]);
    await first.persistence.close();
    const model = new CheckingModel();
    const second = createCheckingPersistence({ vscode: vscodeFor(first.directory), context: { storageUri: { fsPath: path.join(first.directory, 'storage') },
      workspaceState: { get: () => undefined } }, output: { warn: () => {} }, model, inFolder: () => () => true,
    timers: first.time.timers, now: first.time.now });
    const restoring = second.restore();
    assert.ok(restoring instanceof Promise);
    assert.equal(model.fileState(first.uri), undefined, 'nothing has been read yet when restore returns');
    await restoring;
    assert.equal(model.fileState(first.uri), 'checked');
    second.dispose(); first.persistence.dispose();
  } finally { fs.rmSync(first.directory, { recursive: true, force: true }); }
});
