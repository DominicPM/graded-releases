'use strict';

const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { serverCommand, executablePath, serverSettings, serverArguments, startupFailure, protocolMismatch, restartPolicy } = require('../server-launch');

test('automatic startup discovers the workspace build and respects explicit overrides', t => {
  const workspace = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-launch-'));
  t.after(() => fs.rmSync(workspace, { recursive: true, force: true }));
  assert.equal(serverCommand('', workspace), 'graded_lsp');
  const built = path.join(workspace, '_build/default/bin/graded_lsp.exe');
  fs.mkdirSync(path.dirname(built), { recursive: true });
  fs.writeFileSync(built, '#!/bin/sh\nexit 0\n', { mode: 0o755 });
  fs.writeFileSync(path.join(workspace, 'dune-project'), '(lang dune 3.0)\n');
  assert.equal(serverCommand('', workspace), built);
  const nested = path.join(workspace, 'src/mathematics');
  fs.mkdirSync(nested, { recursive: true });
  assert.equal(serverCommand('', nested), built);
  fs.writeFileSync(path.join(nested, 'dune-project'), '(lang dune 3.0)\n');
  assert.equal(serverCommand('', nested), 'graded_lsp');
  assert.equal(serverCommand('graded_lsp', workspace), 'graded_lsp');
  assert.equal(serverCommand('custom/server', workspace), path.join(workspace, 'custom/server'));
  assert.equal(serverCommand('${workspaceFolder}/a server', workspace), path.join(workspace, 'a server'));
  if (process.platform !== 'win32') {
    fs.chmodSync(built, 0o644);
    assert.equal(serverCommand('', workspace), 'graded_lsp');
  }
});

test('startup diagnostics preserve the actual failure and attempted executable', () => {
  const message = startupFailure('/workspace/server', new Error('spawn EACCES'));
  assert.match(message, /"\/workspace\/server"/);
  assert.match(message, /EACCES/);
  assert.match(message, /Graded: Restart Server/);
  assert.doesNotMatch(message, /dune build/);
});

test('launch and setup diagnostics resolve settings the same way', () => {
  const values = { serverPath: 'graded_lsp', ocamlc: 'ocamlfind ocamlc', mlSdk: 'sdk', theoryRoot: '${workspaceFolder}/theories' };
  const settings = serverSettings((name, fallback) => values[name] ?? fallback, '/work');
  assert.equal(settings.command, 'graded_lsp');
  assert.equal(settings.root, path.resolve('/work/theories'));
  assert.equal(settings.ocamlc, 'ocamlfind ocamlc');
  assert.equal(settings.sdk, path.resolve('/work/sdk'));
  assert.deepEqual(serverArguments(settings), ['--root', settings.root, '--ocamlc', 'ocamlfind ocamlc', '--ml-sdk', settings.sdk,
    '--artefacts', 'cache']);
  const defaults = serverSettings((_name, fallback) => fallback, '/work');
  assert.equal(defaults.ocamlc, undefined);
  assert.equal(defaults.sdk, undefined);
  assert.deepEqual(serverArguments({ ...defaults, command: 'graded_lsp', artefacts: 'off' }), ['--root', path.resolve('/work'), '--artefacts', 'off']);
});

test('the library path is passed in order, each entry resolved against the workspace', () => {
  const values = { libraryPath: ['${workspaceFolder}/../shelf', '/opt/graded/mathematics', ''] };
  const settings = serverSettings((name, fallback) => values[name] ?? fallback, '/work');
  assert.deepEqual(settings.libraryPath, [path.resolve('/shelf'), path.resolve('/opt/graded/mathematics')]);
  const args = serverArguments(settings);
  assert.deepEqual(args.slice(2, 6), ['--library-path', path.resolve('/shelf'), '--library-path', path.resolve('/opt/graded/mathematics')]);
  assert.throws(() => serverSettings((name, fallback) => name === 'libraryPath' ? 'shelf' : fallback, '/work'), /must be a list of directories/);
});

test('a protocol mismatch names both versions and the remedy for the older side', () => {
  const older = protocolMismatch('/work/server', 3, 4);
  assert.match(older, /speaks proof protocol 3, but this extension requires proof protocol 4/);
  assert.doesNotMatch(older, /Could not start/);
  assert.match(older, /server is older than the extension: rebuild it with opam exec -- make build/);
  assert.doesNotMatch(older, /editor-package/);
  const newer = protocolMismatch('/work/server', 5, 4);
  assert.match(newer, /extension is older than the server: build it with make editor-package/);
  assert.match(newer, /reload the window/);
  assert.doesNotMatch(newer, /make build|Restart Server/);
  const silent = protocolMismatch('/work/server', undefined, 4);
  assert.match(silent, /speaks no proof protocol/);
  assert.match(silent, /opam exec -- make build/);
  // The project rejects a bare build of every target, so no message recommends it.
  for (const message of [older, newer, silent]) assert.doesNotMatch(message, /@all/);
});

test('server discovery explains where it looked only when it finds nothing', t => {
  const workspace = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-discovery-'));
  t.after(() => fs.rmSync(workspace, { recursive: true, force: true }));
  fs.writeFileSync(path.join(workspace, 'dune-project'), '(lang dune 3.0)\n');
  const nested = path.join(workspace, 'theories');
  fs.mkdirSync(nested);
  const traced = [];
  assert.equal(serverCommand('', nested, line => traced.push(line)), 'graded_lsp');
  assert.deepEqual(traced.map(line => line.split(': ')[1]), [path.join(nested, '_build/default/bin/graded_lsp.exe'),
    path.join(workspace, '_build/default/bin/graded_lsp.exe')]);
  const built = path.join(workspace, '_build/default/bin/graded_lsp.exe');
  fs.mkdirSync(path.dirname(built), { recursive: true });
  fs.writeFileSync(built, '#!/bin/sh\nexit 0\n', { mode: 0o755 });
  traced.length = 0;
  assert.equal(serverCommand('', nested, line => traced.push(line)), built);
  assert.deepEqual(traced, []);
});

test('crashes restart the server until too many fall within the window', () => {
  let clock = 0;
  const policy = restartPolicy(4, 1000, () => clock);
  for (let i = 0; i < 4; ++i) { clock += 100; assert.equal(policy.restart(), true); }
  clock += 100;
  assert.equal(policy.restart(), false);
  const spaced = restartPolicy(4, 1000, () => clock);
  for (let i = 0; i < 10; ++i) { clock += 400; assert.equal(spaced.restart(), true); }
});


test('theory worker count is forwarded and validated', () => {
  const settings = serverSettings((name, fallback) => name === 'jobs' ? 3 : fallback, '/work');
  assert.ok(serverArguments(settings).includes('--jobs'));
  assert.equal(serverArguments(settings)[serverArguments(settings).indexOf('--jobs') + 1], '3');
  // 0, the default, leaves the count to the server.
  assert.ok(!serverArguments({ ...settings, jobs: 0 }).includes('--jobs'));
  assert.throws(() => serverArguments({ ...settings, jobs: -1 }),
    { message: 'The setting graded.jobs is -1, but it must be a nonnegative integer (0 uses the available CPU domains).' });
  assert.throws(() => serverArguments({ ...settings, jobs: null }), /nonnegative integer/);
});

test('the shared server memory budget is forwarded and validated', () => {
  const settings = serverSettings((name, fallback) => name === 'memoryLimit' ? 4096 : fallback, '/work');
  const memory = settings => { const args = serverArguments(settings); return args.slice(args.indexOf('--memory-limit'), args.indexOf('--memory-limit') + 2); };
  assert.deepEqual(memory(settings), ['--memory-limit', '4096']);
  assert.deepEqual(memory({ ...settings, memoryLimit: 0 }), ['--memory-limit', '0']);
  for (const invalid of [-1, 0.5, '4096']) {
    assert.throws(() => serverArguments({ ...settings, memoryLimit: invalid }), /nonnegative integer in MiB or null/);
  }
});

test('theory images are the default in the server\'s own store, and every mode is stated with any configured store', () => {
  const defaults = serverSettings((_name, fallback) => fallback, '/work with spaces');
  assert.equal(defaults.artefacts, 'cache');
  assert.equal(defaults.artefactCache, undefined);
  assert.deepEqual(serverArguments(defaults).slice(-2), ['--artefacts', 'cache']);
  assert.ok(!serverArguments(defaults).includes('--artefact-cache'));
  for (const mode of ['cache', 'verify']) {
    const settings = serverSettings((name, fallback) => ({ artefacts: mode, artefactCache: '${workspaceFolder}/a cache' })[name] ?? fallback, '/work with spaces');
    assert.deepEqual(serverArguments(settings).slice(-4),
      ['--artefacts', mode, '--artefact-cache', path.resolve('/work with spaces/a cache')]);
  }
  const off = serverArguments({ ...defaults, artefacts: 'off' });
  assert.deepEqual(off.slice(-2), ['--artefacts', 'off']);
  assert.ok(!off.includes('--artefact-cache'));
  for (const removed of ['automatic', 'record', 'compiled', 'replay']) {
    assert.throws(() => serverArguments({ ...defaults, artefacts: removed }), /must be cache, off or verify/);
  }
});

test('the executable of a bare command is the one PATH finds first', t => {
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-path-'));
  t.after(() => fs.rmSync(directory, { recursive: true, force: true }));
  const [first, second] = ['first', 'second'].map(name => path.join(directory, name));
  for (const each of [first, second]) fs.mkdirSync(each);
  fs.writeFileSync(path.join(first, 'graded_lsp'), '', { mode: 0o644 });
  fs.writeFileSync(path.join(second, 'graded_lsp'), '#!/bin/sh\n', { mode: 0o755 });
  const environment = { PATH: [first, second].join(':') };
  if (process.platform !== 'win32') assert.equal(executablePath('graded_lsp', environment, 'linux'), path.join(second, 'graded_lsp'));
  assert.equal(executablePath('graded_lsp', { PATH: `${first}-missing` }, 'linux'), undefined);
  assert.equal(executablePath(path.join(second, 'graded_lsp'), {}, 'linux'), path.join(second, 'graded_lsp'));
  assert.equal(executablePath(path.join(second, 'absent'), {}, 'linux'), undefined);
  fs.writeFileSync(path.join(first, 'graded_lsp.EXE'), '', { mode: 0o755 });
  assert.equal(executablePath('graded_lsp', { Path: first, PATHEXT: '.EXE' }, 'win32'), path.join(first, 'graded_lsp.EXE'));
});
