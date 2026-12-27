'use strict';

const { test, afterEach } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { fileURLToPath } = require('node:url');

function deferred() {
  let resolve;
  let reject;
  const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
  return { promise, resolve, reject };
}

/** A term as the server displays it, without spans. */
const term = text => ({ text, spans: [] });
/** A goal concluding [conclusion], with no variables or assumptions, as the server sends one. */
const goal = conclusion => ({ variables: [], assumptions: [], localeFacts: 0, conclusion: term(conclusion), grade: 'I' });
/** The observations [ids] of one proof, each a step after which one goal is open. */
const observed = (...ids) => ids.map(id => ({ id, range: { start: { line: 3, character: 0 }, end: { line: 4, character: 0 } },
  phase: 'after', focused: true, goalCount: 1 }));

/** A copy of a value the extension made in its own context, which compares by content with one made here. */
const plain = value => structuredClone(value);
const { protocolVersion, heartbeatRequest } = require('../server-protocol');
const { conform, schema } = require('./protocol-schema');

/**
 * The extensions a test started and has not stopped. Each is stopped once
 * the test ends, whether it passed or failed, so that a failed assertion
 * cannot leave a typesetting thread or a session running and keep the suite
 * from ending.
 */
const running = new Set();
afterEach(async () => { for (const stop of [...running]) await stop(); });

/**
 * Run the real extension against a deterministic VSCode API boundary, as
 * tests run it unless [extensionMode] says otherwise, with the theory
 * [files] the workspace holds. Commands the extension runs are only recorded,
 * unless [dispatch] has them run its own handlers, as VS Code does.
 */
function harness(settings = {}, { extensionMode = 3, files = [], storage, workspaceMemory = new Map(), dispatch = false } = {}) {
  const handlers = {};
  const clients = [];
  const watchers = [];
  const providers = {};
  const views = {};
  const previews = [];
  const shown = [];
  const executed = [];
  const edits = [];
  const inserted = [];
  const warnings = [];
  const errors = [];
  const decorations = [];
  const fired = [];
  const memory = new Map();
  const timers = new Map();
  const disposables = [];
  let timerId = 0;
  let fileDecorations;
  let inWorkspace = true;
  const disposable = () => {
    const value = { disposed: false, dispose() { this.disposed = true; } };
    disposables.push(value);
    return value;
  };
  const event = name => callback => { handlers[name] = callback; return disposable(); };
  const uri = value => ({ scheme: value.split(':')[0], fsPath: value.startsWith('file:') ? fileURLToPath(value) : value,
    toString: () => value });
  const folder = { uri: uri('file:///work') };
  const document = { uri: uri('file:///work/Test.grd'), languageId: 'graded', version: 1, isClosed: false, lineCount: 12,
    getWordRangeAtPosition: () => 'word', getText: range => range === 'word' ? 'add_comm' : '' };
  const editor = { document, viewColumn: 1, selection: { active: { line: 3, character: 0 } },
    edit: async build => { build({ replace: (range, text) => inserted.push({ range, text }) }); return true; },
    setDecorations: (type, ranges) => decorations.push({ type, ranges }) };
  const status = { visible: false, show() { this.visible = true; }, hide() { this.visible = false; }, dispose() {} };
  const checksStatus = { visible: false, show() { this.visible = true; }, hide() { this.visible = false; }, dispose() {} };
  const statusItems = [];
  // A log output channel, whose entries at every level are kept in order.
  const output = { lines: [], levels: [], show() { this.shown = true; }, dispose() {} };
  for (const level of ['trace', 'debug', 'info', 'warn', 'error']) {
    output[level] = line => { output.lines.push(line); output.levels.push(level); };
  }
  const vscode = {
    Uri: { parse: uri, file: value => uri('file://' + value), joinPath: (root, ...parts) => uri(root.toString() + '/' + parts.join('/')) },
    languages: { registerCompletionItemProvider: () => disposable(),
      getDiagnostics: () => [], onDidChangeDiagnostics: event('diagnostics') },
    extensions: { all: [] },
    // Every event fired, as the URIs or values it carried.
    EventEmitter: class { constructor() { this.event = () => disposable(); } fire(value) { fired.push(value); } dispose() {} },
    CancellationTokenSource: class { constructor() { this.token = { isCancellationRequested: false }; }
      cancel() { this.token.isCancellationRequested = true; } },
    ThemeColor: class { constructor(id) { this.id = id; } },
    OverviewRulerLane: { Left: 1 },
    RelativePattern: class { constructor(root, pattern) { this.root = root; this.pattern = pattern; } },
    StatusBarAlignment: { Left: 1 },
    ExtensionMode: { Production: 1, Development: 2, Test: 3 },
    Range: class { constructor(line, character, endLine, endCharacter) {
      this.start = {line, character}; this.end = {line: endLine, character: endCharacter};
    } },
    MarkdownString: class { constructor(value = '') { this.value = value; }
      appendText(text) { this.value += text.replace(/[\\`*_{}[\]()#+\-.!<>|]/g, '\\$&'); return this; }
      appendMarkdown(markdown) { this.value += markdown; return this; } },
    Hover: class { constructor(contents, range) { this.contents = contents; this.range = range; } },
    Position: class { constructor(line, character) { this.line = line; this.character = character; } },
    Location: class { constructor(uri, range) { this.uri = uri; this.range = range; } },
    WorkspaceEdit: class { constructor() { this.changes = []; }
      replace(uri, range, text) { this.changes.push({uri, range, text}); }
    },
    window: {
      registerWebviewViewProvider: (id, provider) => { providers[id] = provider; return disposable(); },
      registerTreeDataProvider: (id, provider) => { providers[id] = provider; return disposable(); },
      registerFileDecorationProvider: provider => { fileDecorations = provider; return disposable(); },
      createTextEditorDecorationType: options => ({ options, dispose() {} }),
      activeTextEditor: editor, visibleTextEditors: [editor], createOutputChannel: () => output, createStatusBarItem: (...args) => { statusItems.push(args); return args[0] === 'graded.checks' ? checksStatus : status; },
      activeColorTheme: { kind: 2 },
      showErrorMessage: message => { errors.push(message); },
      showTextDocument: async (target, options) => { shown.push({ target, options }); },
      showInformationMessage: async message => { previews.push(message); return 'Replace tactic'; },
      showWarningMessage: async message => { warnings.push(message); return undefined; },
      showQuickPick: async items => items[0],
      onDidChangeActiveTextEditor: event('active'), onDidChangeTextEditorSelection: event('selection'),
      onDidChangeVisibleTextEditors: event('visible'), onDidChangeActiveColorTheme: event('theme')
    },
    workspace: {
      textDocuments: [document], workspaceFolders: [folder], getWorkspaceFolder: () => inWorkspace ? folder : undefined,
      getConfiguration: () => ({ get: (key, fallback) => settings[key] ?? fallback }),
      createFileSystemWatcher: pattern => {
        const watcher = Object.assign(disposable(), { pattern, events: {} });
        for (const name of ['Create', 'Change', 'Delete']) watcher[`onDid${name}`] = callback => { watcher.events[name] = callback; return disposable(); };
        watchers.push(watcher);
        return watcher;
      },
      findFiles: async pattern => files.filter(file => file.startsWith(pattern.root.toString() + '/')).map(uri),
      openTextDocument: async () => ({}),
      asRelativePath: target => target.toString().replace('file:///work/', ''),
      applyEdit: async edit => { edits.push(edit); return true; },
      onDidChangeTextDocument: event('change'), onDidCloseTextDocument: event('close'), onDidOpenTextDocument: event('opened'),
      onDidChangeWorkspaceFolders: event('folders'), onDidChangeConfiguration: event('configuration')
    },
    commands: { executeCommand: async (...args) => { executed.push(args); if (dispatch && handlers[args[0]]) return handlers[args[0]](...args.slice(1)); return undefined; }, registerCommand: (name, callback) => {
      handlers[name] = callback;
      if (name === 'graded.showGoals') handlers.show = callback;
      if (name === 'graded.restartServer') handlers.restart = callback;
      return disposable();
    } }
  };
  class LanguageClient {
    constructor(id, _name, server, options) {
      this.id = id;
      this.server = server; this.options = options; this.starting = deferred(); this.requests = []; this.stopped = false;
      this.notifications = {};
      clients.push(this);
    }
    // Every payload a test delivers or answers with has a shape the server could send.
    onNotification(name, handler) { this.notifications[name] = payload => { conform(name, payload); return handler(payload); }; return disposable(); }
    notify(message) { this.notifications['graded/status'](message); }
    onDidChangeState(handler) { this.changeState = handler; return disposable(); }
    // As the real client does, a start that fails is logged with a notification it insists on.
    start() {
      this.changeState({ oldState: State.Stopped, newState: State.Starting });
      return this.starting.promise.catch(error => { this.error("Graded client: couldn't create connection to server.", error, 'force'); throw error; });
    }
    get outputChannel() { return this.options.outputChannel; }
    error(message, _data, showNotification = true) {
      this.outputChannel.appendLine(`[Error] ${message}`);
      if (showNotification) vscode.window.showErrorMessage(message);
    }
    stop() { this.stopped = true; return Promise.resolve(); }
    setTrace(value) { this.trace = value; return Promise.resolve(); }
    sendRequest(name, params, token) {
      const result = deferred();
      this.requests.push({ name, params, token, ...result, resolve: value => { conform(name, value); result.resolve(value); } });
      return result.promise;
    }
  }
  const State = { Stopped: 1, Running: 2, Starting: 3 };
  const CloseAction = { DoNotRestart: 1, Restart: 2 };
  const ErrorAction = { Continue: 1, Shutdown: 2 };
  const module = { exports: {} };
  const filename = path.resolve(__dirname, '../extension.js');
  vm.runInNewContext(fs.readFileSync(filename, 'utf8'), {
    module, require: name => name === 'vscode' ? vscode : name === 'vscode-languageclient/node'
      ? { LanguageClient, State, CloseAction, ErrorAction, Trace: { fromString: value => `trace:${value}` } }
      : name.startsWith('./') ? require(path.resolve(__dirname, '..', name)) : require(name),
    setTimeout: (callback, delay) => { const id = ++timerId; timers.set(id, { callback, delay }); return id; },
    clearTimeout: id => timers.delete(id)
  }, { filename });
  const api = module.exports.activate({ subscriptions: [], extensionUri: uri('file:///extension'), extensionMode,
    storageUri: storage && uri(`file://${storage}`),
    workspaceState: { get: key => workspaceMemory.get(key), update: async (key, value) => { if (value === undefined) workspaceMemory.delete(key); else workspaceMemory.set(key, value); } },
    globalState: { get: (key, fallback) => memory.get(key) ?? fallback, update: async (key, value) => { memory.set(key, value); } } });
  const stop = async () => { running.delete(stop); await module.exports.deactivate(); };
  running.add(stop);
  /** Resolve a view as VS Code does when it is first shown. */
  const resolve = id => {
    if (views[id]) return views[id];
    const view = { visible: true, show() {}, onDidDispose() {}, onDidChangeVisibility() {},
      webview: { cspSource: 'https://webview', asWebviewUri: value => value.toString(),
        messages: [], postMessage(message) { this.messages.push(message); },
        onDidReceiveMessage(callback) {
          // A real Goals page sends the revision it has rendered with every action.
          this.receive = message => callback(id === 'graded.goals'
            ? { revision: this.messages.at(-1)?.revision, ...message } : message);
        } } };
    providers[id].resolveWebviewView(view);
    views[id] = view;
    return view;
  };
  return {
    State, clients, watchers, previews, statusItems, files, providers,
    // The watchers of the language servers, whose roots are paths; the explorer's are URIs.
    serverWatchers: () => watchers.filter(watcher => typeof watcher.pattern?.root === 'string'), edits, inserted, warnings, errors, handlers, document, editor, vscode, status, checksStatus, output, shown,
    executed, decorations, memory, api,
    /** The URIs whose explorer decorations changed since the last call. */
    redrawn: () => fired.splice(0).flatMap(value => Array.isArray(value) ? value.map(uri => uri.toString()) : []),
    goals: () => resolve('graded.goals').webview, library: () => resolve('graded.library').webview,
    symbols: () => resolve('graded.symbols').webview, fileDecoration: target => fileDecorations.provideFileDecoration(target),
    text: () => api.proofState(),
    /** Run what is due; [waited], the milliseconds that have passed, also reaches longer timers. */
    tick: async (waited = 10000) => {
      for (const [id, { callback, delay }] of [...timers]) if (delay <= waited) { timers.delete(id); callback(); }
      await new Promise(resolve => setImmediate(resolve));
    },
    ready: async () => { clients.at(-1).starting.resolve(); await new Promise(resolve => setImmediate(resolve)); },
    reply: (request, version = document.version, conclusion = 'T') => request.resolve({
      uri: document.uri.toString(), version, generation: 1, state: 'checked', goals: [goal(conclusion)],
      observation: request.params.observation ?? 0, observations: observed(0, 1),
      proofRange: {start: {line: request.params.position.line, character: 0}, end: {line: request.params.position.line + 1, character: 0}}
    }),
    removeWorkspace: () => { inWorkspace = false; handlers.folders({ removed: [folder] }); },
    restoreWorkspace: () => { inWorkspace = true; handlers.folders({ removed: [] }); },
    stop
  };
}

test('startup failures are actionable and do not retry until requested', async () => {
  const settings = {};
  const h = harness(settings);
  h.clients[0].starting.reject(new Error('spawn graded_lsp ENOENT'));
  await eventually(h, () => h.status.text === '$(error) Graded: server unavailable');
  assert.match(h.text(), /Could not start Graded server "graded_lsp"/);
  assert.match(h.text(), /opam exec -- make build/);
  assert.equal(h.status.text, '$(error) Graded: server unavailable');
  assert.equal(h.status.command, 'graded.restartServer');
  // One notification, the extension's, which says what to do; the client's own message is only logged.
  assert.equal(h.errors.length, 1);
  assert.match(h.errors[0], /^Graded: Could not start Graded server "graded_lsp"[\s\S]*opam exec -- make build/);
  assert.ok(h.output.lines.some(line => line.includes("couldn't create connection")));
  assert.equal(h.clients[0].options.initializationFailedHandler(new Error('refused')), false);
  // The typesetting thread starts with the server and reports, whenever it
  // gets there, a package it lacks; only the server's lines are counted.
  const reported = () => h.output.lines.filter(line => !line.startsWith('Mathematics typesetting:'));
  const notifications = reported().length;
  for (let i = 0; i < 3; ++i) {
    h.handlers.selection({ textEditor: h.editor }); await h.tick();
  }
  assert.equal(h.clients.length, 1);
  assert.equal(reported().length, notifications);
  settings.serverPath = '${workspaceFolder}/build/custom server';
  await h.handlers.restart();
  assert.equal(h.clients.length, 2);
  assert.equal(h.clients[1].server.command, '/work/build/custom server');
  await h.ready();
  await eventually(h, () => h.clients[1].requests.length > 0);
  h.reply(h.clients[1].requests[0]);
  await eventually(h, () => /⊢ T/.test(h.text()));
  assert.equal(h.status.command, 'graded.showGoals');
  // The item has its own identity and name in the status bar's menu.
  assert.deepEqual(h.statusItems, [['graded.status', 1, 10], ['graded.checks', 1, 9]]);
  assert.equal(h.status.name, 'Graded');
  assert.equal(h.serverWatchers()[0].disposed, true);
  await h.stop();
});

test('a failed start offers what would help', async () => {
  const h = harness();
  const offered = [];
  h.vscode.window.showErrorMessage = async (message, ...items) => { offered.push(items); return 'Show Setup Diagnostics'; };
  h.clients[0].starting.reject(new Error('spawn graded_lsp ENOENT'));
  await h.tick();
  assert.deepEqual(offered.at(-1), ['Restart Server', 'Show Setup Diagnostics']);
  assert.ok(h.executed.some(([command]) => command === 'graded.setupDiagnostics'));
  await h.stop();
});

test('only tests are given the extension\'s inner state', async () => {
  const h = harness({}, { extensionMode: 1 });
  assert.equal(h.api, undefined);
  await h.ready(); await h.stop();
});

test('an invalid worker count is reported once as a setup failure, not thrown on every cursor move', async () => {
  const settings = { jobs: -1 };
  const h = harness(settings);
  assert.equal(h.clients.length, 0);
  await h.tick();
  const message = 'The setting graded.jobs is -1, but it must be a nonnegative integer (0 uses the available CPU domains). Correct it, then run Graded: Restart Server.';
  assert.equal(h.text(), message);
  assert.equal(h.status.text, '$(error) Graded: invalid settings');
  assert.equal(h.status.tooltip, message);
  const reported = h.errors.filter(line => line === `Graded: ${message}`).length;
  assert.equal(reported, 1);
  for (let i = 0; i < 3; ++i) { h.handlers.selection({ textEditor: h.editor }); await h.tick(); }
  assert.equal(h.errors.filter(line => line === `Graded: ${message}`).length, reported);
  settings.jobs = 2;
  await h.handlers.restart();
  assert.equal(h.clients.length, 1);
  assert.deepEqual([...h.clients[0].server.args.slice(-4, -2)], ['--jobs', '2']);
  await h.ready(); await h.stop();
});

test('edits mark displayed proofs out of date immediately and discard an older response', async () => {
  const h = harness();
  await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  assert.match(h.text(), /⊢ T/);
  h.handlers.selection({ textEditor: h.editor }); await h.tick();
  const obsolete = h.clients[0].requests[1];
  h.document.version = 2;
  h.handlers.change({ document: h.document, contentChanges: [{ range: { start: { line: 9, character: 0 }, end: { line: 9, character: 0 } }, text: 'x' }] });
  assert.equal(h.api.snapshot().stale, true);
  h.reply(obsolete, 1, 'obsolete'); await h.tick();
  assert.doesNotMatch(h.text(), /obsolete/);
  h.reply(h.clients[0].requests[2], 2, 'current'); await h.tick();
  assert.match(h.text(), /⊢ current/);
  await h.stop();
});

test('closing a document invalidates in-flight proof requests and the proof display', async () => {
  const h = harness();
  await h.ready(); await h.tick();
  h.document.isClosed = true;
  h.handlers.close(h.document);
  h.reply(h.clients[0].requests[0]); await h.tick();
  assert.match(h.text(), /theory was closed/);
  assert.equal(h.status.visible, false);
  await h.stop();
});

test('removing a workspace stops its server and prevents stale proof publication', async () => {
  const h = harness();
  await h.ready(); await h.tick();
  h.removeWorkspace();
  h.reply(h.clients[0].requests[0]); await h.tick();
  assert.match(h.text(), /outside the workspace's folders, so no server checks it\. Add its folder to the workspace/);
  // The status bar says so too, and offers to add the folder.
  assert.equal(h.status.visible, true);
  assert.equal(h.status.text, '$(info) Graded: outside the workspace');
  assert.equal(h.status.command, 'workbench.action.addRootFolder');
  assert.equal(h.clients[0].stopped, true);
  assert.equal(h.serverWatchers()[0].disposed, true);
  await h.stop();
});

test('a folder added again accepts its new server\'s replies from generation zero', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.clients[0].notify({ uri: h.document.uri.toString(), version: 1, generation: 5, state: 'checked' });
  h.removeWorkspace(); h.restoreWorkspace();
  assert.equal(h.clients.length, 2);
  await h.ready(); await h.tick();
  const request = h.clients[1].requests.at(-1);
  request.resolve({ uri: h.document.uri.toString(), version: 1, generation: 0, state: 'checked',
    goals: [goal('fresh server')], observation: 0, observations: observed(0),
    proofRange: { start: { line: 3, character: 0 }, end: { line: 4, character: 0 } } });
  await h.tick();
  assert.match(h.text(), /⊢ fresh server/);
  await h.stop();
});

test('failure of a removed server cannot discard its replacement session', async () => {
  const h = harness();
  h.removeWorkspace(); h.restoreWorkspace();
  assert.equal(h.clients.length, 2);
  await h.ready();
  h.clients[0].starting.reject(new Error('old server failed'));
  await h.tick();
  h.handlers.selection({ textEditor: h.editor }); await h.tick();
  assert.equal(h.clients.length, 2);
  // The client logs its old server's failure, but nothing is reported or shown of it.
  assert.deepEqual(h.errors, []);
  assert.doesNotMatch(h.text(), /old server failed/);
  await h.stop();
});

test('shutdown disposes watchers and subscriptions even during server startup', async () => {
  const h = harness();
  const stopping = h.stop();
  await h.ready(); await stopping;
  assert.equal(h.clients[0].stopped, true);
  assert.equal(h.serverWatchers()[0].disposed, true);
  assert.equal(h.clients[0].requests.length, 0);
});


test('the Goals view opens in the panel, never in an editor column, and keeps the source focused', async () => {
  const h = harness(); await h.ready(); await h.tick();
  assert.deepEqual(h.executed.filter(([command]) => command.endsWith('.focus') || command.startsWith('workbench.')).map(([command]) => command),
    ['graded.goals.focus', 'workbench.action.focusActiveEditorGroup']);
  h.reply(h.clients[0].requests[0]); await h.tick();
  const goals = h.goals();
  const state = goals.messages.at(-1);
  assert.equal(state.current.version, 1);
  h.handlers.selection({ textEditor: h.editor }); await h.tick();
  assert.equal(h.executed.filter(([command]) => command === 'graded.goals.focus').length, 1);
  assert.match(goals.html, /Content-Security-Policy/);
  assert.doesNotMatch(goals.html, /unsafe-inline/);
  const showing = h.handlers.show(); await h.tick();
  const requested = h.clients[0].requests.at(-1);
  assert.equal(requested.name, 'graded/goals');
  h.reply(requested); await showing;
  await h.stop();
});

test('dependency invalidation disables historical proof actions at the same buffer version', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  h.clients[0].notify({uri:h.document.uri.toString(), version:1, generation:2, state:'pending'});
  const state = h.goals().messages.at(-1);
  assert.equal(state.current.stale, true);
  assert.equal(state.current.version, 1);
  await h.stop();
});

test('revealing the Goals view automatically can be disabled', async () => {
  const h = harness({revealGoals:false});
  assert.equal(h.executed.filter(([command]) => command === 'graded.goals.focus').length, 0);
  await h.ready(); await h.stop();
});

test('a slower search reply cannot replace a newer search', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const view = h.library();
  view.receive({type: 'search', query: 'old'}); await h.tick();
  const older = h.clients[0].requests.at(-1);
  assert.equal(older.name, 'graded/search');
  view.receive({type: 'search', query: 'new'}); await h.tick();
  const newer = h.clients[0].requests.at(-1);
  assert.equal(older.token.isCancellationRequested, true);
  newer.resolve({generation: 1, version: 1, items: [], total: 2}); await h.tick();
  older.reject(new Error('cancelled')); await h.tick();
  assert.equal(view.messages.at(-1).result.total, 2);
  await h.stop();
});

test('a new generation from an edit elsewhere in the folder brings the state at the cursor up to date', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const asked = h.clients[0].requests.length;
  // The active document is not waiting, so the server sends it no status of its own.
  h.clients[0].notifications['graded/theories']({ generation: 2, theories: [] });
  assert.equal(h.api.snapshot().stale, true);
  await h.tick();
  const again = h.clients[0].requests.slice(asked).find(request => request.name === 'graded/goals');
  assert.ok(again, 'the state at the cursor is asked for again');
  again.resolve({ uri: h.document.uri.toString(), version: 1, generation: 2, state: 'checked', goals: [goal('T')],
    observation: 0, observations: observed(0), proofRange: {start: {line: 3, character: 0}, end: {line: 4, character: 0}} });
  await h.tick();
  assert.equal(h.api.snapshot().stale, undefined);
  await h.stop();
});

test('another folder\'s new generation leaves the state shown alone', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const other = { uri: h.vscode.Uri.parse('file:///other'), name: 'other', index: 1 };
  const document = { uri: h.vscode.Uri.parse('file:///other/B.grd'), languageId: 'graded', version: 1, isClosed: false };
  const editor = { document, viewColumn: 1, selection: { active: { line: 3, character: 0 } }, setDecorations() {} };
  h.vscode.workspace.workspaceFolders.push(other);
  h.vscode.workspace.textDocuments.push(document);
  h.vscode.workspace.getWorkspaceFolder = uri => uri.toString().startsWith('file:///other/') ? other : h.vscode.workspace.workspaceFolders[0];
  h.vscode.window.activeTextEditor = editor;
  h.handlers.active(editor); await h.ready(); await h.tick();
  const request = h.clients[1].requests[0];
  request.resolve({ uri: document.uri.toString(), version: 1, generation: 1, state: 'checked', goals: [goal('B')],
    observation: 0, observations: observed(0), proofRange: {start: {line: 3, character: 0}, end: {line: 4, character: 0}} });
  await h.tick();
  const asked = h.clients[1].requests.length;
  h.clients[0].notifications['graded/theories']({ generation: 2, theories: [] });
  await h.tick();
  assert.equal(h.api.snapshot().uri, document.uri.toString());
  assert.equal(h.api.snapshot().stale, undefined);
  assert.equal(h.clients[1].requests.length, asked);
  await h.stop();
});

test('a failed folder\'s notification restarts that folder\'s server, not the active theory\'s', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const other = { uri: h.vscode.Uri.parse('file:///other'), name: 'other', index: 1 };
  const document = { uri: h.vscode.Uri.parse('file:///other/B.grd'), languageId: 'graded', version: 1, isClosed: false };
  const editor = { document, viewColumn: 1, selection: { active: { line: 3, character: 0 } }, setDecorations() {} };
  h.vscode.workspace.workspaceFolders.push(other);
  h.vscode.workspace.textDocuments.push(document);
  h.vscode.workspace.getWorkspaceFolder = uri => uri.toString().startsWith('file:///other/') ? other : h.vscode.workspace.workspaceFolders[0];
  // Folder B's server fails to start while its theory is shown...
  h.vscode.window.activeTextEditor = editor;
  h.handlers.active(editor); await h.tick();
  const offered = [];
  h.vscode.window.showErrorMessage = async (message, ...items) => { offered.push(items); return 'Restart Server'; };
  h.clients[1].starting.reject(new Error('spawn graded_lsp ENOENT'));
  await h.tick();
  // ...and its notification is answered once the active theory is A's.
  h.vscode.window.activeTextEditor = h.editor;
  h.handlers.active(h.editor); await h.tick();
  const restart = h.executed.find(([command]) => command === 'graded.restartServer');
  assert.deepEqual(restart, ['graded.restartServer', 'file:///other']);
  const before = h.clients.length;
  await h.handlers['graded.restartServer'](restart[1]); await h.ready(); await h.tick();
  assert.equal(h.clients[0].stopped, false);
  assert.equal(h.clients.length, before + 1);
  assert.equal(h.clients.at(-1).options.workspaceFolder, other);
  await h.stop();
});

test('a search outside any proof reports what it found', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.clients[0].requests[0].resolve({ uri: h.document.uri.toString(), version: 1, generation: 1, state: 'checked', goals: [],
    observations: [], message: 'No proof at this position.' });
  await h.tick();
  const view = h.library();
  view.receive({type: 'search', query: 'add'}); await h.tick();
  const search = h.clients[0].requests.at(-1);
  assert.equal(search.name, 'graded/search');
  search.resolve({generation: 1, version: 1, items: [], total: 7}); await h.tick();
  assert.equal(view.messages.at(-1).result.total, 7);
  await h.stop();
});

test('pending proof tools and history cannot replace another lemma with the same observation number', async () => {
  for (const type of ['search', 'observation']) {
    const h = harness(); await h.ready(); await h.tick();
    h.reply(h.clients[0].requests[0]); await h.tick();
    const goals = h.goals();
    const asking = type === 'search' ? h.library() : goals;
    // The cursor refresh is sent first, but the old proof is still displayed
    // when the user invokes its tool. Replies retain normal server order.
    h.editor.selection.active = {line: 9, character: 0};
    h.handlers.selection({textEditor: h.editor}); await h.tick();
    const refresh = h.clients[0].requests.at(-1);
    asking.receive({type, query: 'T', id: 1}); await h.tick();
    const tool = h.clients[0].requests.at(-1);
    assert.equal(tool.params.position.line, 3);
    h.reply(refresh, 1, 'other lemma'); await h.tick();
    if (type === 'observation') h.reply(tool, 1, 'old lemma');
    else tool.resolve({generation: 1, version: 1, items: [], total: 0});
    await h.tick();
    assert.equal(goals.messages.at(-1).current.goals[0].conclusion.text, 'other lemma');
    assert.equal(goals.messages.at(-1).result, undefined);
    // The Library keeps no proof of its own, so it says why its search came to nothing.
    if (type === 'search') {
      assert.equal(asking.messages.at(-1).result.message, 'Waiting for an up-to-date proof state…');
      await h.tick();
      h.reply(h.clients[0].requests.at(-1)); await h.tick();
      assert.deepEqual([h.clients[0].requests.at(-1).name, h.clients[0].requests.at(-1).params.position.line], ['graded/search', 9]);
    }
    await h.stop();
  }
});

/** A harness showing a proof, which the server's next generation has then outdated. */
async function outdated(h) {
  await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  h.clients[0].notify({ uri: h.document.uri.toString(), version: 1, generation: 2, state: 'pending' });
}

test('a search on an out-of-date state waits quietly for the next one and runs there', async () => {
  const h = harness(); await outdated(h);
  const view = h.library();
  await view.receive({type: 'search', query: 'add'}); await h.tick();
  assert.equal(view.messages.at(-1).result.message, 'Waiting for an up-to-date proof state…');
  assert.deepEqual(h.errors, []);
  const refresh = h.clients[0].requests.at(-1);
  assert.equal(refresh.name, 'graded/goals');
  refresh.resolve({ uri: h.document.uri.toString(), version: 1, generation: 2, state: 'checked', goals: [goal('T')],
    observation: 0, observations: observed(0), proofRange: {start: {line: 3, character: 0}, end: {line: 4, character: 0}} });
  await h.tick();
  const search = h.clients[0].requests.at(-1);
  assert.deepEqual([search.name, search.params.query, search.params.generation], ['graded/search', 'add', 2]);
  await h.stop();
});

test('a state the server has already moved on from is read again without an error', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const view = h.library();
  await view.receive({type: 'search', query: 'add'}); await h.tick();
  const asked = h.clients[0].requests.length;
  h.clients[0].requests.at(-1).reject(Object.assign(new Error('superseded'), { code: -32801 })); await h.tick();
  assert.equal(view.messages.at(-1).result.message, 'Waiting for an up-to-date proof state…');
  assert.deepEqual(h.errors, []);
  await h.tick();
  assert.equal(h.clients[0].requests.slice(asked).at(-1).name, 'graded/goals');
  await h.stop();
});

test('an action on an out-of-date state is explained in the view, by what will bring it up to date', async () => {
  const h = harness(); await outdated(h);
  const view = h.goals();
  await view.receive({type: 'step', delta: 1}); await h.tick();
  assert.match(view.messages.at(-1).result.message, /being read again/);
  assert.deepEqual(h.errors, []);
  await view.receive({type: 'stopFollowing'});
  await h.library().receive({type: 'search', query: 'add'}); await h.tick();
  assert.match(h.library().messages.at(-1).result.message, /Follow the cursor/);
  assert.deepEqual(h.errors, []);
  await h.stop();
});

test('documentation that cannot be read is logged, since hovering asked for nothing', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  await h.library().receive({type: 'documentation', kind: 'fact', name: 'add_comm', id: 1}); await h.tick();
  h.clients[0].requests.at(-1).reject(new Error('no such fact')); await h.tick();
  assert.deepEqual(h.errors, []);
  assert.ok(h.output.lines.includes('Documentation: no such fact'));
  await h.stop();
});

test('a tooltip superseded in its own view is cancelled quietly, and leaves the other view\'s alone', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  await h.goals().receive({type: 'documentation', kind: 'fact', name: 'add_comm', id: 1}); await h.tick();
  const goals = h.clients[0].requests.at(-1);
  await h.library().receive({type: 'documentation', kind: 'fact', name: 'add_assoc', id: 2}); await h.tick();
  const first = h.clients[0].requests.at(-1);
  assert.equal(goals.token.isCancellationRequested, false);
  await h.library().receive({type: 'documentation', kind: 'fact', name: 'mul_comm', id: 3}); await h.tick();
  assert.equal(first.token.isCancellationRequested, true);
  assert.equal(goals.token.isCancellationRequested, false);
  const cancelled = Object.assign(new Error('Request cancelled'), { code: -32800 });
  first.reject(cancelled); await h.tick();
  assert.ok(!h.output.lines.some(line => line.startsWith('Documentation:')));
  await h.stop();
});

test('the notation in scope says when there is no theory to read it from', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.vscode.window.activeTextEditor = undefined;
  h.handlers.close(h.document);
  const view = h.symbols();
  await view.receive({type: 'notation'}); await h.tick();
  assert.match(view.messages.at(-1).notation.message, /Open a Graded theory/);
  await h.stop();
});

test('a repeated status does not ask for the proof state again, and one for a document not shown never does', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const uri = h.document.uri.toString();
  const goalRequests = () => h.clients[0].requests.filter(({ name }) => name === 'graded/goals').length;
  h.clients[0].notify({ uri, version: 1, generation: 1, state: 'checking' }); await h.tick();
  const once = goalRequests();
  assert.ok(once > 1);
  h.clients[0].notify({ uri, version: 1, generation: 1, state: 'checking', imports: { checked: 4, total: 9, current: [], more: 0 } }); await h.tick();
  assert.equal(goalRequests(), once);
  const other = { uri: h.vscode.Uri.parse('file:///work/B.grd'), languageId: 'graded', version: 1, isClosed: false };
  h.vscode.workspace.textDocuments.push(other);
  h.clients[0].notify({ uri: other.uri.toString(), version: 1, generation: 1, state: 'checked' }); await h.tick();
  assert.equal(goalRequests(), once);
  await h.stop();
});

test('asking for a new proof state cancels the request for the old one', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const first = h.clients[0].requests[0];
  h.handlers.selection({ textEditor: h.editor }); await h.tick();
  assert.equal(first.token.isCancellationRequested, true);
  assert.equal(h.clients[0].requests.at(-1).token.isCancellationRequested, false);
  await h.stop();
});

test('stepping shows the neighbouring step of the state shown, and stops following the cursor', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const stepped = () => h.clients[0].requests.filter(({ name, params }) => name === 'graded/goals' && !params.background).at(-1);
  await h.goals().receive({ type: 'step', delta: 1 }); await h.tick();
  assert.equal(stepped().params.observation, 1);
  h.reply(stepped()); await h.tick();
  assert.equal(h.api.snapshot().observation, 1);
  assert.equal(h.goals().messages.at(-1).follow, false);
  h.handlers['graded.previousProofState'](); await h.tick();
  assert.equal(stepped().params.observation, 0);
  await h.stop();
});

test('pausing, resuming and rechecking tell the server, and read the proof state again', async () => {
  for (const [command, action] of [['pauseChecking', 'pause'], ['resumeChecking', 'resume'], ['recheck', 'recheck']]) {
    const h = harness(); await h.ready(); await h.tick();
    h.reply(h.clients[0].requests[0]); await h.tick();
    const asked = h.handlers[`graded.${command}`]();
    await h.tick();
    const request = h.clients[0].requests.at(-1);
    assert.deepEqual([request.name, request.params.action], ['graded/checking', action]);
    request.resolve(null);
    await asked;
    assert.equal(h.api.snapshot().stale, true);
    await h.tick();
    assert.equal(h.clients[0].requests.at(-1).name, 'graded/goals');
    await h.stop();
  }
});

test('moving the cursor does not read a settled pin again, but a new generation and an explicit recheck do', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  await h.handlers['graded.pinProofLocation']();
  const pinReads = () => h.clients[0].requests.filter(({ name, params }) => name === 'graded/goals' && params.background && params.observation === undefined);
  const answer = async generation => {
    const goals = h.clients[0].requests.filter(({ name, params }) => name === 'graded/goals' && !params.background);
    const reply = { uri: h.document.uri.toString(), version: 1, generation, state: 'checked', goals: [goal('T')], observations: [],
      proofRange: {start: {line: 3, character: 0}, end: {line: 4, character: 0}}, observation: 0 };
    goals.at(-1).resolve(reply); await h.tick();
    for (const request of pinReads()) request.resolve(reply);
    await h.tick();
  };
  const move = async () => { h.handlers.selection({ textEditor: h.editor }); await h.tick(); };
  await move(); await answer(1);
  assert.equal(pinReads().length, 1);
  await move(); await answer(1);
  assert.equal(pinReads().length, 1, 'a settled pin is not asked for again');
  h.clients[0].notifications['graded/theories']({ generation: 2, theories: [] });
  await h.tick(); await answer(2);
  assert.equal(pinReads().length, 2, 'a new generation is read again');
  const { pins, revision } = h.goals().messages.at(-1);
  await h.goals().receive({ type: 'recheckPin', id: pins[0].id, revision }); await h.tick();
  assert.equal(pinReads().length, 3, 'as is one the user asks for');
  await h.stop();
});

test('pins preserve frozen snapshots while tracked anchors relocate through edits', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const webview = h.goals();
  await h.handlers['graded.freezeProofState'](); await h.handlers['graded.pinProofLocation']();
  h.document.version = 2;
  h.handlers.change({document:h.document, contentChanges:[{
    range:{start:{line:0,character:0},end:{line:0,character:0}}, text:'\n'
  }]});
  const [frozen, tracked] = webview.messages.at(-1).pins;
  assert.equal(frozen.snapshot.position.line, 3);
  assert.equal(tracked.anchor.line, 4);
  assert.equal(frozen.stale, true);
  assert.equal(tracked.stale, true);
  await h.stop();
});

test('a file the server cannot name explains the naming rule in the pane and warns once', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const message = 'This file is outside the theory root, so it has no theory name. A theory\'s name is its path beneath the theory root /work: Demo/Example.grd is the theory Demo.Example.';
  const unnamed = request => request.resolve({ uri: h.document.uri.toString(), version: 1, generation: 0, state: 'failed',
    message, diagnostic: { code: 'workspace.name', message }, goals: [], observations: [] });
  unnamed(h.clients[0].requests[0]); await h.tick();
  assert.match(h.text(), /^Failed/);
  assert.match(h.text(), /outside the theory root/);
  assert.deepEqual(h.warnings, [`Graded: This file cannot be checked. ${message}`]);
  h.handlers.selection({ textEditor: h.editor }); await h.tick();
  unnamed(h.clients[0].requests.at(-1)); await h.tick();
  assert.equal(h.warnings.length, 1);
  await h.stop();
});

test('an automatic server restart resets session state so the proof pane recovers', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  h.reply(client.requests[0]); await h.tick();
  client.notify({ uri: h.document.uri.toString(), version: 1, generation: 5, state: 'checked' }); await h.tick();
  const before = h.goals().messages.at(-1).current.session;
  // The language client respawns the process; the new server counts from zero.
  client.changeState({ oldState: h.State.Running, newState: h.State.Starting });
  assert.match(h.text(), /stopped unexpectedly/);
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  await h.tick();
  const request = client.requests.at(-1);
  assert.equal(request.name, 'graded/goals');
  request.resolve({ uri: h.document.uri.toString(), version: 1, generation: 0, state: 'checked',
    goals: [goal('after restart')], observation: 0, observations: observed(0),
    proofRange: { start: { line: 3, character: 0 }, end: { line: 4, character: 0 } } });
  await h.tick();
  assert.match(h.text(), /⊢ after restart/);
  const current = h.goals().messages.at(-1).current;
  assert.equal(current.goals[0].conclusion.text, 'after restart');
  assert.notEqual(current.session, before);
  assert.equal(h.clients.length, 1);
  await h.stop();
});

test('the server must speak the extension\'s proof protocol', async () => {
  const h = harness();
  const client = h.clients[0];
  client.initializeResult = { capabilities: { experimental: { gradedProofProtocol: 3 } } };
  await h.ready(); await h.tick();
  assert.ok(client.stopped);
  assert.ok(h.output.lines.some(line => line.includes(`requires proof protocol ${protocolVersion}`)));
  await h.stop();
});

test('the extension, the server and the protocol reference name one proof protocol version', () => {
  const repository = path.resolve(__dirname, '../../..');
  const server = fs.readFileSync(path.join(repository, 'src/editor/lsp_session.ml'), 'utf8');
  const documented = fs.readFileSync(path.join(repository, 'docs/editor-protocol.md'), 'utf8');
  assert.deepEqual([...server.matchAll(/"gradedProofProtocol", integer (\d+)/g)].map(match => Number(match[1])), [protocolVersion]);
  assert.deepEqual([...documented.matchAll(/`experimental\.gradedProofProtocol: (\d+)`/g)].map(match => Number(match[1])), [protocolVersion]);
});

test('the notifications and requests the extension names are exactly those the server answers and the reference documents', () => {
  const { notifications, requests } = require('../server-protocol');
  const repository = path.resolve(__dirname, '../../..');
  const documented = new Set([...fs.readFileSync(path.join(repository, 'docs/editor-protocol.md'), 'utf8').matchAll(/`(graded\/[a-zA-Z]+)`/g)].map(match => match[1]));
  const served = new Set([...fs.readFileSync(path.join(repository, 'src/editor/lsp_request.ml'), 'utf8').matchAll(/"(graded\/[a-zA-Z]+)" -> Some/g)].map(match => match[1]));
  const sent = ['src/editor/lsp_session.ml', 'src/editor/checking_notification.ml', 'bin/graded_lsp.ml']
    .map(file => fs.readFileSync(path.join(repository, file), 'utf8')).join('');
  for (const name of Object.values(requests)) {
    assert.ok(documented.has(name), `${name} is documented`);
    assert.ok(served.has(name), `${name} is a request the server answers`);
  }
  for (const name of Object.values(notifications)) {
    assert.ok(documented.has(name), `${name} is documented`);
    assert.ok(sent.includes(`"${name}"`), `${name} is a notification the server sends`);
  }
  // Nothing the server answers or documents is missing from the extension's table.
  const named = new Set([...Object.values(requests), ...Object.values(notifications)]);
  for (const name of [...served, ...documented]) assert.ok(named.has(name), `${name} has a name in server-protocol.js`);
  // Every notification has a shape in the schema, whose payloads the tests of both sides check, and the schema names no other.
  assert.deepEqual(Object.keys(schema.notifications).sort(), Object.values(notifications).sort());
  for (const name of Object.keys(schema.results)) assert.ok(Object.values(requests).includes(name), `${name} is a request the extension sends`);
});

test('hover documentation typesets mathematics and trusts only its declaration links', async () => {
  const h = harness();
  await h.ready(); await h.tick();
  const { provideHover } = h.clients[0].options.middleware;
  const position = { line: 2, character: 5 };
  const hover = await provideHover(h.document, position, undefined, async () => ({
    contents: [{ value: '```graded\nf : nat\n```\n\n---\n\n![formula](graded-math:inline,a%20k%20%2B%20a%20l%20%3D%20a%20%28k%20%2B%20l%29) and [`g`](graded:fact/A.g).' }],
    range: 'range' }));
  const [content] = hover.contents;
  assert.ok(content instanceof h.vscode.MarkdownString);
  // A typesetting thread that could not start says why, such as a missing package.
  assert.deepEqual(h.output.lines.filter(line => line.startsWith('Mathematics typesetting:')), []);
  assert.match(content.value, /!\[inline mathematics: a k \+ a l = a \(k \+ l\)\]\(data:image\/svg\+xml;base64,/);
  assert.doesNotMatch(content.value, /`a k \+ a l = a \(k \+ l\)`/);
  const link = content.value.match(/\]\(command:graded\.openEntity\?([^)]*)\)/);
  assert.deepEqual(JSON.parse(decodeURIComponent(link[1])),
    [{ uri: h.document.uri.toString(), position, kind: 'fact', name: 'A.g' }]);
  assert.deepEqual(plain(content.isTrusted), { enabledCommands: ['graded.openEntity'] });
  assert.equal(content.supportHtml, false);
  assert.equal(hover.range, 'range');
  assert.equal(await provideHover(h.document, position, undefined, async () => null), null);
  await h.stop();
});

test('a documentation link opens the declaration it names and nothing else', async () => {
  const h = harness();
  await h.ready(); await h.tick();
  const client = h.clients[0];
  const open = h.handlers['graded.openEntity'];
  const before = client.requests.length;
  for (const argument of [undefined, { uri: h.document.uri.toString(), position: { line: 0, character: 0 }, kind: 'shell', name: 'x' },
    { uri: h.document.uri.toString(), position: { line: 0, character: 0 }, kind: 'fact', name: 'x'.repeat(2000) },
    { uri: 'file:///work/Other.grd', position: { line: 0, character: 0 }, kind: 'fact', name: 'x' }]) {
    await open(argument);
  }
  assert.equal(client.requests.length, before);
  const opening = open({ uri: h.document.uri.toString(), position: { line: 1, character: 2 }, kind: 'constant', name: 'A.f' });
  await new Promise(resolve => setImmediate(resolve));
  const request = client.requests.at(-1);
  assert.equal(request.name, 'graded/definition');
  assert.deepEqual(plain(request.params), { textDocument: { uri: h.document.uri.toString() }, kind: 'constant', name: 'A.f' });
  request.resolve([{ uri: 'file:///work/A.grd', range: { start: { line: 4, character: 0 }, end: { line: 6, character: 3 } } }]);
  await opening;
  assert.equal(h.shown.at(-1).target.toString(), 'file:///work/A.grd');
  assert.deepEqual(plain(h.shown.at(-1).options.selection.start), { line: 4, character: 0 });
  await h.stop();
});

test('every theory in the workspace reaches the server, which explains files outside the theory root', async () => {
  const h = harness({ theoryRoot: 'theories' });
  const client = h.clients[0];
  assert.deepEqual([...client.server.args.slice(0, 2)], ['--root', '/work/theories']);
  assert.equal(client.options.documentSelector[0].pattern, '/work/**/*.grd');
  await h.ready(); await h.stop();
});

test('a folder\'s theory glob leaves out exactly the theories of the folders nested in it', () => {
  const { theoryPattern } = require('../session');
  // The glob forms the pattern uses, read as VS Code reads them.
  const segment = glob => glob.replace(/\[!([^\]]*)\]|\[(.)\]|\*\*\/|\*|\?|[.^$+()|\]]/g, (token, excluded, literal) =>
    excluded !== undefined ? `[^${excluded}/]` : literal !== undefined ? literal.replace(/[\\^$.*+?()[\]{}|]/g, '\\$&')
      : { '**/': '(?:.*/)?', '*': '[^/]*', '?': '[^/]' }[token] ?? `\\${token}`);
  const matcher = glob => {
    const [, root, list] = /^(.*?)\{([^}]*)\}$/.exec(glob);
    return new RegExp(`^${segment(root)}(?:${list.split(',').map(segment).join('|')})$`);
  };
  const matches = matcher(theoryPattern('/w o[r]k', ['/w o[r]k/sub', '/w o[r]k/lib/deep']));
  for (const file of ['A.grd', 'subway/E.grd', 'su/F.grd', 's/G.grd', 'lib/D.grd', 'lib/deeper/G.grd', 'x/lib/deep/H.grd', 'other/x/y/Z.grd'])
    assert.ok(matches.test(`/w o[r]k/${file}`), file);
  for (const file of ['sub/B.grd', 'sub/inner/I.grd', 'lib/deep/C.grd', 'lib/deep/x/J.grd', 'A.txt'])
    assert.ok(!matches.test(`/w o[r]k/${file}`), file);
  assert.equal(theoryPattern('/work'), '/work/**/*.grd');
});

test('a theory in a nested workspace folder reaches only that folder\'s server', async () => {
  const h = harness();
  await h.ready(); await h.tick();
  const nested = { uri: h.vscode.Uri.parse('file:///work/sub') };
  h.vscode.workspace.workspaceFolders.push(nested);
  h.handlers.folders({ added: [nested], removed: [] });
  await h.tick(); await h.tick();
  // The enclosing folder's server starts again without the nested folder's theories.
  assert.equal(h.clients[0].stopped, true);
  assert.equal(h.clients.length, 2);
  const pattern = h.clients[1].options.documentSelector[0].pattern;
  assert.match(pattern, /^\/work\/\{\*\.grd,.*\}$/);
  assert.ok(!pattern.includes('sub/'));
  await h.ready(); await h.tick();
  h.vscode.workspace.workspaceFolders.pop();
  h.handlers.folders({ added: [], removed: [nested] });
  await h.tick(); await h.tick();
  assert.equal(h.clients[1].stopped, true);
  assert.equal(h.clients.at(-1).options.documentSelector[0].pattern, '/work/**/*.grd');
  await h.ready(); await h.stop();
});

test('client identifiers are never reused within a session', async () => {
  const h = harness();
  h.removeWorkspace(); h.restoreWorkspace();
  h.removeWorkspace(); h.restoreWorkspace();
  const ids = h.clients.map(client => client.id);
  assert.equal(ids.length, 3);
  assert.equal(new Set(ids).size, ids.length);
  await h.ready(); await h.stop();
});

test('a server given up on after repeated crashes shows a stopped state and how to restart it', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  const { closed } = client.options.errorHandler;
  for (let i = 0; i < 4; ++i) {
    assert.equal(closed().action, 2);
    client.changeState({ oldState: h.State.Running, newState: h.State.Stopped });
    assert.match(h.text(), /is restarting/);
    client.changeState({ oldState: h.State.Stopped, newState: h.State.Starting });
    client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  }
  const refusal = closed();
  assert.equal(refusal.action, 1);
  assert.equal(refusal.handled, true);
  client.changeState({ oldState: h.State.Running, newState: h.State.Stopped });
  assert.doesNotMatch(h.text(), /is restarting/);
  assert.match(h.text(), /crashed 5 times/);
  assert.match(h.text(), /Run Graded: Restart Server/);
  assert.equal(h.status.text, '$(error) Graded: server stopped');
  const sent = client.requests.length;
  h.handlers.selection({ textEditor: h.editor }); await h.tick();
  assert.equal(client.requests.length, sent);
  assert.match(h.text(), /crashed 5 times/);
  await h.handlers.restart();
  assert.equal(h.clients.length, 2);
  await h.ready(); await h.stop();
});

test('a restart that fails to start leaves the server stopped', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  client.changeState({ oldState: h.State.Running, newState: h.State.Stopped });
  client.changeState({ oldState: h.State.Stopped, newState: h.State.Starting });
  client.error('Restarting server failed', new Error('spawn EACCES'), 'force');
  client.changeState({ oldState: h.State.Starting, newState: h.State.Stopped });
  assert.match(h.text(), /could not be restarted/);
  assert.equal(h.errors.length, 1);
  assert.match(h.errors[0], /could not be restarted\. Run Graded: Restart Server/);
  assert.equal(h.status.text, '$(error) Graded: server stopped');
  await h.stop();
});

test('setup diagnostics report the paths the server is launched with', async () => {
  const settings = { ocamlc: '${workspaceFolder}/tools/ocamlc', mlSdk: '${workspaceFolder}/_build/default/src', theoryRoot: 'theories' };
  const h = harness(settings);
  const args = [...h.clients[0].server.args];
  await h.ready(); await h.tick();
  await h.handlers['graded.setupDiagnostics']();
  const shown = h.output.lines.join('\n');
  assert.deepEqual(args, ['--root', '/work/theories', '--ocamlc', '/work/tools/ocamlc', '--ml-sdk', '/work/_build/default/src',
    '--artefacts', 'cache']);
  assert.match(shown, /^OCaml compiler: \/work\/tools\/ocamlc$/m);
  assert.match(shown, /^Worker SDK: \/work\/_build\/default\/src$/m);
  assert.match(shown, /^Theory root: \/work\/theories$/m);
  assert.match(shown, /^Proof protocol: this extension speaks \d+$/m);
  await h.stop();
});

test('the trace view preserves WP branches and opens the method that produced them', async () => {
  const h = harness();
  await h.ready();
  const { uri } = h.document;
  const range = new h.vscode.Range(3, 2, 3, 15);
  h.vscode.TreeItem = class {
    constructor(label, collapsibleState) { Object.assign(this, { label, collapsibleState }); }
  };
  h.vscode.TreeItemCollapsibleState = { None: 0, Collapsed: 1 };
  h.vscode.languages.getDiagnostics = () => [[uri, [
    { code: 'proof.incomplete', message: 'unsolved goal', range },
    { code: { value: 'proof.trace' }, range,
      message: 'sep\nTrace:\n  introduction\n    wp step: return\n    wp premise: ownership\n  cancellation' }
  ]]];
  const view = h.providers['graded.trace'];
  const reports = view.getChildren();
  assert.equal(reports.length, 1);
  const item = view.getTreeItem(reports[0]);
  assert.equal(item.description, 'Test.grd:4');
  assert.deepEqual(item.command.arguments, [uri, { selection: range, preserveFocus: true }]);
  const [section] = view.getChildren(reports[0]);
  const [introduction, cancellation] = view.getChildren(section);
  assert.equal(view.getTreeItem(introduction).collapsibleState, 1);
  assert.deepEqual(view.getChildren(introduction).map(row => row.line), ['wp step: return', 'wp premise: ownership']);
  assert.equal(view.getTreeItem(cancellation).label, 'cancellation');
  h.vscode.languages.getDiagnostics = () => [];
  h.handlers.diagnostics({});
  assert.deepEqual(view.getChildren(), []);
  await h.stop();
});

test('the trace setting reaches each running server, and again when it changes', async () => {
  const settings = { 'trace.server': 'messages' };
  const h = harness(settings); await h.ready(); await h.tick();
  h.clients[0].changeState({ oldState: h.State.Starting, newState: h.State.Running });
  assert.equal(h.clients[0].trace, 'trace:messages');
  settings['trace.server'] = 'verbose';
  h.handlers.configuration({ affectsConfiguration: name => name === 'graded.trace.server' });
  await h.tick();
  assert.equal(h.clients[0].trace, 'trace:verbose');
  await h.stop();
});

test('setup diagnostics show the arguments the server is started with', async () => {
  const h = harness({ jobs: 3 }); await h.ready(); await h.tick();
  await h.handlers['graded.setupDiagnostics']();
  assert.ok(h.output.lines.some(line => /^Server arguments: --root \/work --jobs 3 --artefacts cache$/.test(line)));
  await h.stop();
});

test('setup diagnostics with no theory open describe every workspace folder', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.vscode.window.activeTextEditor = undefined;
  h.handlers.close(h.document);
  h.vscode.workspace.workspaceFolders.push({ uri: h.vscode.Uri.parse('file:///other') });
  await h.handlers['graded.setupDiagnostics']();
  assert.ok(h.output.lines.includes('Workspace: /work'));
  assert.ok(h.output.lines.includes('Workspace: /other'));
  await h.stop();
});

test('setup diagnostics say whether the server is running, starting, stopped or not yet started', async () => {
  const h = harness({ serverPath: '/nonexistent/graded_lsp' });
  const diagnostics = async () => {
    const before = h.output.lines.length;
    await h.handlers['graded.setupDiagnostics']();
    return h.output.lines.slice(before);
  };
  const state = async () => (await diagnostics()).find(line => line.startsWith('Server state: '));
  assert.equal(await state(), 'Server state: starting');
  assert.ok(h.output.lines.includes('Server: /nonexistent/graded_lsp, which is not an executable file'));
  const client = h.clients[0];
  const digest = 'a'.repeat(64);
  client.initializeResult = {
    serverInfo: { version: 'b'.repeat(64) },
    capabilities: { experimental: {
      gradedProofProtocol: protocolVersion,
      gradedRuntime: { frontendIdentity: digest, proofCache: '/actual/cache' }
    } }
  };
  await h.ready(); await h.tick();
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  assert.match(await state(), /^Server state: running, speaking proof protocol \d+$/);
  const shown = await diagnostics();
  assert.ok(shown.includes(`Running frontend: ${digest}`));
  assert.ok(shown.includes('Running proof cache: "/actual/cache"'));
  assert.ok(shown.includes('Proof cache: the server default'));
  client.changeState({ oldState: h.State.Running, newState: h.State.Starting });
  assert.equal(await state(), 'Server state: restarting after it stopped unexpectedly');
  assert.ok(!(await diagnostics()).some(line => line.startsWith('Running frontend:') || line.startsWith('Running proof cache:')));
  client.changeState({ oldState: h.State.Starting, newState: h.State.Stopped });
  assert.match(await state(), /^Server state: server stopped: The Graded server could not be restarted/);
  await h.stop();
  const { Sessions } = require('../session');
  const unopened = new Sessions({}, { LanguageClient: class {} }, {}, () => {}, {});
  assert.equal(unopened.describe('file:///work'), 'not started; it starts when a theory of this folder is opened');
});

test('command failures are reported with the Graded prefix instead of escaping', async () => {
  const h = harness();
  h.clients[0].starting.reject(new Error('spawn graded_lsp ENOENT'));
  await h.tick();
  const [shown, logged] = [h.errors.length, h.output.lines.length];
  await h.handlers['graded.pauseChecking']();
  assert.ok(h.errors.slice(shown).some(line => /^Graded: Could not start Graded server/.test(line)));
  // The same failure is logged as an error.
  assert.ok(h.output.lines.slice(logged).some((line, index) => /^Could not start Graded server/.test(line)
    && h.output.levels[logged + index] === 'error'));
  await h.stop();
});

test('a server that leaves the proof state unanswered is said to be silent, until it answers', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const request = h.clients[0].requests[0];
  await h.tick(); await h.tick(20000);
  assert.match(h.goals().messages.at(-1).failure, /has not answered for 20 seconds/);
  h.reply(request); await h.tick();
  assert.equal(h.goals().messages.at(-1).failure, undefined);
  await h.stop();
});

test('a previous step that cannot be read leaves the state shown as it was', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.clients[0].requests[0].resolve({ uri: h.document.uri.toString(), version: 1, generation: 1, state: 'checked', goals: [goal('T')],
    observation: 1, observations: observed(0, 1), proofRange: {start: {line: 3, character: 0}, end: {line: 4, character: 0}} });
  await h.tick();
  h.clients[0].requests.at(-1).reject(Object.assign(new Error('superseded'), { code: -32801 })); await h.tick();
  assert.equal(h.goals().messages.at(-1).failure, undefined);
  assert.notEqual(h.goals().messages.at(-1).current.stale, true);
  await h.stop();
});

test('a server that crashes while coming back is still restarting, and one that cannot start is stopped', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  client.changeState({ oldState: h.State.Running, newState: h.State.Starting });
  assert.equal(client.options.errorHandler.closed().action, 2);
  client.changeState({ oldState: h.State.Starting, newState: h.State.Stopped });
  assert.notEqual(h.status.text, '$(error) Graded: server stopped');
  client.changeState({ oldState: h.State.Stopped, newState: h.State.Starting });
  client.changeState({ oldState: h.State.Starting, newState: h.State.Stopped });
  assert.equal(h.status.text, '$(error) Graded: server stopped');
  await h.stop();
});

test('a server that will not stop does not prevent a restart', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.clients[0].stop = () => Promise.reject(new Error('Stopping the server timed out'));
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.clients.length, 2);
  assert.deepEqual(h.errors, []);
  assert.ok(h.output.lines.some(line => line.includes('Stopping the server timed out')));
  await h.stop();
});

test('a crashed server that comes back speaking another protocol is stopped and explained', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  client.changeState({ oldState: h.State.Running, newState: h.State.Starting });
  client.initializeResult = { capabilities: { experimental: { gradedProofProtocol: 3 } } };
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  await h.tick();
  assert.equal(client.stopped, true);
  assert.equal(h.status.text, '$(error) Graded: server unavailable');
  assert.ok(h.text().includes(`speaks proof protocol 3, but this extension requires proof protocol ${protocolVersion}`));
  assert.equal(h.errors.filter(line => /speaks proof protocol 3/.test(line)).length, 1);
  await h.stop();
});

test('a server speaking another protocol is reported as such, without startup advice', async () => {
  const h = harness();
  h.clients[0].initializeResult = { capabilities: { experimental: { gradedProofProtocol: 3 } } };
  await h.ready(); await h.tick();
  assert.ok(h.text().includes(`speaks proof protocol 3, but this extension requires proof protocol ${protocolVersion}`));
  assert.doesNotMatch(h.text(), /Could not start/);
  assert.equal(h.text().match(/Restart Server/g).length, 1);
  await h.stop();
});

test('the status bar names a paused document', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.clients[0].notify({ uri: h.document.uri.toString(), version: 1, generation: 1, state: 'paused' });
  assert.equal(h.status.text, '$(debug-pause) Graded: paused');
  await h.stop();
});

test('the status bar says which theory a document waits behind, and how far its imports have loaded', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const uri = h.document.uri.toString();
  const notify = message => { h.clients[0].notify({ uri, version: 1, ...message }); h.handlers.active(h.editor); };
  notify({ generation: 1, state: 'pending', queuedBehind: 'file:///work/Algebra/Groups.grd' });
  assert.equal(h.status.text, '$(clock) Graded: waiting for Groups.grd');
  notify({ generation: 1, state: 'checking' });
  assert.equal(h.status.text, '$(sync~spin) Graded: checking');
  notify({ generation: 1, state: 'checking', imports: { checked: 4, total: 12, current: [], more: 0 } });
  assert.equal(h.status.text, '$(sync~spin) Graded: loading imports (4 of 12)');
  // A tally that cannot be one is ignored.
  notify({ generation: 1, state: 'checking', imports: { checked: 13, total: 12, current: [], more: 0 } });
  assert.equal(h.status.text, '$(sync~spin) Graded: checking');
  notify({ generation: 2, state: 'pending' });
  assert.equal(h.status.text, '$(clock) Graded: pending');
  await h.stop();
});

test('the status bar names the import being checked, and its tooltip every one the server names', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const uri = h.document.uri.toString();
  const notify = message => { h.clients[0].notify({ uri, version: 1, ...message }); h.handlers.active(h.editor); };
  notify({ generation: 1, state: 'checking',
    imports: { checked: 81, total: 11288, current: ['Data.Tree.Rose', 'Algebra.Groups.Basic'], more: 0 } });
  assert.equal(h.status.text, '$(sync~spin) Graded: loading imports (81 of 11288) — Data.Tree.Rose +1');
  assert.match(h.status.tooltip.value, /^Loading imports: 81 of 11288 checked\\\.\nChecking now:\nData\\\.Tree\\\.Rose\nAlgebra\\\.Groups\\\.Basic\n\n/);
  // An edit's new generation waits while the superseded check goes on loading them.
  notify({ generation: 2, state: 'pending', imports: { checked: 90, total: 11288, current: ['Data.Tree.Rose'], more: 0 } });
  assert.equal(h.status.text, '$(sync~spin) Graded: loading imports (90 of 11288) — Data.Tree.Rose');
  notify({ generation: 2, state: 'pending' });
  assert.equal(h.status.text, '$(clock) Graded: pending');
  assert.doesNotMatch(h.status.tooltip.value, /Loading imports/);
  await h.stop();
});

test('the status bar says how far a check has found its imports, until it counts them', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const uri = h.document.uri.toString();
  const notify = message => { h.clients[0].notify({ uri, version: 1, ...message }); h.handlers.active(h.editor); };
  notify({ generation: 1, state: 'checking', discovery: { read: 40, found: 95, latest: 'Data.Tree.Rose' } });
  assert.equal(h.status.text, '$(sync~spin) Graded: finding imports (40 of 95 read) — Data.Tree.Rose');
  assert.match(h.status.tooltip.value, /^Finding imports: 40 of the 95 theories found so far read\\\.\nRead last:\nData\\\.Tree\\\.Rose\n\n/);
  // A status that says nothing more keeps the account, and one that cannot be one is ignored.
  notify({ generation: 1, state: 'checking' });
  assert.equal(h.status.text, '$(sync~spin) Graded: finding imports (40 of 95 read) — Data.Tree.Rose');
  notify({ generation: 1, state: 'checking', discovery: { read: 96, found: 95, latest: 'Data.Tree.Rose' } });
  assert.equal(h.status.text, '$(sync~spin) Graded: checking');
  // Once every import is known, the tally of their checks replaces it.
  notify({ generation: 1, state: 'checking', imports: { checked: 4, total: 120, current: [], more: 0 } });
  assert.equal(h.status.text, '$(sync~spin) Graded: loading imports (4 of 120)');
  await h.stop();
});

test('Check Theories in Folder asks the server to check every theory beneath the folder, by name', async () => {
  const h = harness({ theoryRoot: 'theories' }, { files: ['file:///work/theories/Lib/Deep/B.grd', 'file:///work/theories/Lib/A.grd',
    'file:///work/theories/Other.grd'] });
  await h.ready(); await h.tick();
  const client = h.clients[0];
  const done = h.handlers['graded.checkFolder'](h.vscode.Uri.parse('file:///work/theories/Lib'));
  await h.tick();
  const checks = client.requests.filter(({ name }) => name === 'graded/check');
  assert.deepEqual(plain(checks.map(({ params }) => params.names)), [['Lib.A', 'Lib.Deep.B']], 'one request for each server');
  checks[0].resolve({ refused: [{ name: 'Lib.Deep.B', message: 'The theory Lib.Deep.B cannot be read.' }] });
  await done;
  assert.ok(h.warnings.some(message => /^Graded: 1 of the 2 theories in .* could not be checked/.test(message)));
  assert.ok(h.output.lines.some(line => line.includes('Lib.Deep.B: The theory Lib.Deep.B cannot be read.')));
  const several = h.handlers['graded.checkFolder'](h.vscode.Uri.parse('file:///work/theories/Lib'),
    [h.vscode.Uri.parse('file:///work/theories/Lib'), h.vscode.Uri.parse('file:///work/theories/Lib/Deep')]);
  await h.tick();
  const asked = client.requests.filter(({ name }) => name === 'graded/check').slice(1);
  assert.deepEqual(plain(asked.map(({ params }) => params.names)), [['Lib.A', 'Lib.Deep.B']], 'nested selections ask for each theory once');
  asked.forEach(({ resolve }) => resolve({ refused: [] }));
  await several;
  await h.handlers['graded.checkFolder'](h.vscode.Uri.parse('file:///work/elsewhere'));
  assert.ok(h.previews.some(message => /holds no theories beneath the theory root/.test(message)));
  await h.stop();
});

test('a folder of very many theories is checked only once confirmed', async () => {
  const files = Array.from({ length: 501 }, (_, index) => `file:///work/theories/Lib/T${index}.grd`);
  const h = harness({ theoryRoot: 'theories' }, { files });
  await h.ready(); await h.tick();
  const asked = [];
  h.vscode.window.showWarningMessage = async (message, options, ...items) => { asked.push({ message, options, items }); return undefined; };
  const requests = () => h.clients[0].requests.filter(({ name }) => name === 'graded/check');
  await h.handlers['graded.checkFolder'](h.vscode.Uri.parse('file:///work/theories/Lib'));
  assert.equal(asked.length, 1);
  assert.match(asked[0].message, /holds 501 theories/);
  assert.deepEqual(plain(asked[0].options), { modal: true });
  assert.equal(requests().length, 0, 'declining asks the server for nothing');
  h.vscode.window.showWarningMessage = async () => 'Check Theories';
  const confirmed = h.handlers['graded.checkFolder'](h.vscode.Uri.parse('file:///work/theories/Lib'));
  await h.tick();
  assert.equal(requests().length, 1);
  assert.equal(requests()[0].params.names.length, 501);
  requests()[0].resolve({ refused: [] });
  await confirmed;
  await h.stop();
});

test('the extension activates for a workspace holding theories, so that its commands and explorer marks exist before one is opened', () => {
  const { activationEvents, contributes } = require('../package.json');
  assert.deepEqual(activationEvents, ['workspaceContains:**/*.grd']);
  // The contexts that show the folder commands are set at activation, from the workspace's theories.
  const gated = contributes.menus.commandPalette.concat(contributes.menus['explorer/context']).map(({ when }) => when).join(' ');
  assert.match(gated, /graded\.hasTheories/);
  assert.match(gated, /graded\.theoryFolders/);
});

test('a server that is gone is shown in red in the status bar, and a rebuilt or silent one in yellow', async () => {
  const h = harness({}, {});
  h.clients[0].starting.reject(new Error('spawn graded_lsp ENOENT'));
  await h.tick();
  assert.equal(h.status.backgroundColor.id, 'statusBarItem.errorBackground');
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.status.backgroundColor, undefined);
  await h.stop();
});

test('a server that does not answer in time is shown as not responding until it does', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  const symbols = () => client.requests.filter(({ name }) => name === heartbeatRequest);
  await h.tick(30000);
  assert.equal(symbols().length, 1, 'a cheap request is sent every half minute');
  assert.equal(h.status.backgroundColor, undefined);
  await h.tick(30000);
  assert.equal(h.status.text, '$(warning) Graded: server not responding');
  assert.equal(h.status.backgroundColor.id, 'statusBarItem.warningBackground');
  assert.equal(h.status.command, 'graded.restartServer');
  assert.ok(h.warnings.some(message => /has not answered for 30 seconds/.test(message)));
  const before = h.warnings.length;
  await h.tick(30000);
  assert.equal(symbols().length, 1, 'no further request while one waits');
  assert.equal(h.warnings.length, before, 'the silence is reported once');
  symbols()[0].resolve(null);
  await h.tick();
  assert.notEqual(h.status.text, '$(warning) Graded: server not responding');
  assert.equal(h.status.backgroundColor, undefined);
  await h.tick(30000);
  assert.equal(symbols().length, 2, 'the beats go on');
  await h.stop();
});

test('a server that answers a beat with an error is alive, and one that stops is no longer asked', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  await h.tick(30000);
  client.requests.find(({ name }) => name === heartbeatRequest).reject(new Error('busy'));
  await h.tick();
  await h.tick(30000);
  assert.equal(h.status.backgroundColor, undefined);
  assert.equal(client.requests.filter(({ name }) => name === heartbeatRequest).length, 2);
  await h.stop();
  await h.tick(30000);
  assert.equal(client.requests.filter(({ name }) => name === heartbeatRequest).length, 2);
});

/** A server executable that reports [build] for --version, as graded_lsp does. */
function executable(directory, build) {
  const file = path.join(directory, 'graded_lsp.exe');
  fs.writeFileSync(file, `#!/bin/sh\necho "graded_lsp.exe 2026-12-27, build ${build}"\n# ${build}\n`, { mode: 0o755 });
  return file;
}

const buildA = 'a'.repeat(64);
const buildB = 'b'.repeat(64);

/**
 * Wait, in real time, for [condition] to hold, running what is due meanwhile:
 * a started process, a built executable or a file watcher belongs to the real
 * world, and on a loaded machine its event can take seconds to arrive.
 */
async function eventually(h, condition) {
  const deadline = Date.now() + 15000;
  while (!condition() && Date.now() < deadline) { await h.tick(); await new Promise(resolve => setTimeout(resolve, 20)); }
  assert.ok(condition(), 'the condition never held');
}

/**
 * Stop [h]'s servers and watchers when test [t] ends, whatever its outcome:
 * a failed assertion that left a server watching its executable would keep
 * the test file from ending. A client still starting, as a test that failed
 * before its server answered leaves one, is let start, since stopping waits
 * for its start.
 */
function stoppedAfter(t, h) {
  t.after(async () => {
    for (const client of h.clients) client.starting.resolve();
    await h.stop();
  });
  return h;
}

/** A running server of [build], whose executable is replaced as [replace] says, stopped when [t] ends. */
async function rebuildable(t, settings, directory) {
  const server = executable(directory, buildA);
  const h = stoppedAfter(t, harness({ serverPath: server, ...settings }, { dispatch: true }));
  h.clients[0].initializeResult = { serverInfo: { version: buildA }, capabilities: { experimental: { gradedProofProtocol: protocolVersion, gradedRuntime: {} } } };
  await h.ready(); await h.tick();
  h.clients[0].changeState({ oldState: h.State.Starting, newState: h.State.Running });
  await h.tick();
  return { h, server };
}

test('a rebuilt server executable is noticed, offered as a restart, and shown in the status bar until then', async t => {
  const directory = fs.mkdtempSync(path.join(require('node:os').tmpdir(), 'graded-rebuild-'));
  t.after(() => fs.rmSync(directory, { recursive: true, force: true }));
  const { h, server } = await rebuildable(t, {}, directory);
  const offered = [];
  h.vscode.window.showInformationMessage = async (message, ...items) => { offered.push([message, ...items]); return undefined; };
  // Touching the file, or writing the same build, is nothing to restart for.
  fs.writeFileSync(server, fs.readFileSync(server), { mode: 0o755 });
  await h.tick(); await h.tick(); await h.tick();
  await new Promise(resolve => setTimeout(resolve, 300)); await h.tick();
  assert.deepEqual(offered, []);
  assert.equal(h.status.backgroundColor, undefined);
  executable(directory, buildB);
  await eventually(h, () => offered.length > 0);
  assert.deepEqual(offered, [['Graded: The Graded server was rebuilt. Restart it to check with the new build.', 'Restart Server']]);
  assert.match(h.status.text, /rebuilt/);
  assert.equal(h.status.backgroundColor.id, 'statusBarItem.warningBackground');
  assert.ok(h.output.lines.some(line => line.includes(buildB) && line.includes(buildA)));
  // Once told, it is not told again for the same build.
  await h.tick(); await h.tick(); await new Promise(resolve => setTimeout(resolve, 100)); await h.tick();
  assert.equal(offered.length, 1);
  // Restarting starts the new executable and clears the warning.
  h.vscode.window.showInformationMessage = async () => undefined;
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.clients.length, 2);
  assert.equal(h.status.backgroundColor, undefined);
  assert.doesNotMatch(h.status.text, /rebuilt/);
});

test('graded.autoRestartOnRebuild restarts a rebuilt server by itself, saying so', async t => {
  const directory = fs.mkdtempSync(path.join(require('node:os').tmpdir(), 'graded-rebuild-'));
  t.after(() => fs.rmSync(directory, { recursive: true, force: true }));
  const { h } = await rebuildable(t, { autoRestartOnRebuild: true }, directory);
  const told = [];
  h.vscode.window.showInformationMessage = async (message, ...items) => { told.push([message, ...items]); return undefined; };
  executable(directory, buildB);
  await eventually(h, () => h.clients.length === 2);
  assert.deepEqual(told, [['Graded: The Graded server was rebuilt. Restarting it to use the new build.']]);
  await h.ready();
});

test('a server executable that appears after a failed start starts the server by itself', async t => {
  const directory = fs.mkdtempSync(path.join(require('node:os').tmpdir(), 'graded-built-'));
  t.after(() => fs.rmSync(directory, { recursive: true, force: true }));
  const server = path.join(directory, 'graded_lsp.exe');
  const h = stoppedAfter(t, harness({ serverPath: server }, { dispatch: true }));
  h.clients[0].starting.reject(new Error('spawn ENOENT'));
  await h.tick(); await h.tick();
  assert.equal(h.status.text, '$(error) Graded: server unavailable');
  const told = [];
  h.vscode.window.showInformationMessage = async (message, ...items) => { told.push([message, ...items]); return undefined; };
  executable(directory, buildA);
  await eventually(h, () => h.clients.length === 2);
  assert.deepEqual(told, [['Graded: The Graded server was built. Starting it again.']]);
  await h.ready();
});

test('the status bar counts the theories asked for, and stopping withdraws the rest', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const context = key => h.executed.filter(([command, name]) => command === 'setContext' && name === key).at(-1)?.[2];
  client.notifications['graded/checks']({ done: 2, total: 5 });
  assert.ok(h.checksStatus.visible);
  assert.equal(h.checksStatus.text, '$(sync~spin) Graded: theories 2 of 5');
  assert.deepEqual(h.checksStatus.accessibilityInformation, { label: 'Graded: theories 2 of 5' });
  assert.equal(h.checksStatus.command, 'graded.stopCheckingTheories');
  assert.equal(context('graded.checkingTheories'), true);
  const stopping = h.handlers['graded.stopCheckingTheories']();
  await h.tick();
  const cancel = client.requests.find(({ name }) => name === 'graded/checkCancel');
  assert.ok(cancel);
  cancel.resolve(null);
  await stopping;
  client.notifications['graded/checks']({ done: 0, total: 0 });
  assert.ok(!h.checksStatus.visible);
  assert.equal(context('graded.checkingTheories'), false);
  // A finished batch is not shown either.
  client.notifications['graded/checks']({ done: 4, total: 4 });
  assert.ok(!h.checksStatus.visible);
  await h.stop();
});

test('only folders holding theories beneath the theory root offer to check them', async () => {
  const h = harness({ theoryRoot: 'theories' }, { files: ['file:///work/theories/Lib/Deep/B.grd', 'file:///work/theories/Lib/A.grd'] });
  await h.ready(); await h.tick(); await h.tick();
  const context = key => h.executed.filter(([command, name]) => command === 'setContext' && name === key).at(-1)?.[2];
  assert.deepEqual([...context('graded.theoryFolders')].sort(), ['/work/theories', '/work/theories/Lib', '/work/theories/Lib/Deep']);
  assert.equal(context('graded.hasTheories'), true);
  const { menus } = require('../package.json').contributes;
  assert.match(menus['explorer/context'].find(({ command }) => command === 'graded.checkFolder').when, /resourcePath in graded\.theoryFolders/);
  assert.equal(menus.commandPalette.find(({ command }) => command === 'graded.checkFolder').when, 'graded.hasTheories');
  await h.stop();
});

test('commands are offered in the palette only while they can act', async () => {
  const { commands, menus } = require('../package.json').contributes;
  const palette = new Map(menus.commandPalette.map(({ command, when }) => [command, when]));
  for (const { command, title, category } of commands) {
    assert.equal(category, 'Graded', command);
    assert.doesNotMatch(title, /^Graded/, command);
    // Only Setup Diagnostics and Restart Server, which failure messages name,
    // help before a theory is open.
    const always = ['graded.setupDiagnostics', 'graded.restartServer'];
    assert.equal(palette.has(command), !always.includes(command), command);
  }
  const h = harness(); await h.ready(); await h.tick();
  const working = () => h.executed.filter(([command, key]) => command === 'setContext' && key === 'graded.theory').at(-1)?.[2];
  assert.equal(working(), true);
  h.document.isClosed = true;
  h.handlers.close(h.document);
  assert.equal(working(), false);
  await h.stop();
});

test('the walkthrough shows files that ship and runs commands that exist', () => {
  const { contributes, icon } = require('../package.json');
  const root = path.resolve(__dirname, '..');
  assert.ok(fs.existsSync(path.join(root, icon)));
  const ours = new Set(contributes.commands.map(({ command }) => command));
  const views = new Set(Object.values(contributes.views).flat().map(({ id }) => `${id}.focus`));
  for (const { steps } of contributes.walkthroughs) {
    for (const { id, description, media } of steps) {
      assert.ok(fs.existsSync(path.join(root, media.markdown)), id);
      for (const [, command] of description.matchAll(/\(command:(graded\.[\w.]+)/g)) assert.ok(ours.has(command) || views.has(command), command);
    }
  }
});

test('every setting may be read for a folder, as the extension reads them, except the views\' own', () => {
  const { properties } = require('../package.json').contributes.configuration;
  // The views serve every folder of the window at once, so their face is the window's.
  const window = ['graded.views.termFont'];
  for (const [name, { scope }] of Object.entries(properties)) {
    assert.ok(window.includes(name) ? scope === 'window' : ['resource', 'machine-overridable'].includes(scope), name);
  }
  // The executables and the number of checks belong to the machine, which a workspace may override.
  for (const name of ['graded.serverPath', 'graded.ocamlc', 'graded.jobs']) assert.equal(properties[name].scope, 'machine-overridable', name);
});

test('changing a server setting offers to restart the server with it', async () => {
  const settings = {};
  const h = harness(settings); await h.ready(); await h.tick();
  const offered = [];
  h.vscode.window.showInformationMessage = async (message, ...items) => { offered.push([message, ...items]); return items[0]; };
  h.handlers.configuration({ affectsConfiguration: name => name === 'graded.revealGoals' });
  await h.tick();
  assert.deepEqual(offered, []);
  settings.jobs = 2;
  h.handlers.configuration({ affectsConfiguration: (name, scope) => name === 'graded.jobs' && scope.toString() === 'file:///work' });
  await h.tick(); await h.tick();
  assert.deepEqual(offered, [['Graded: The Graded server settings changed. Restart the server to use them.', 'Restart Server']]);
  assert.equal(h.clients[0].stopped, true);
  assert.deepEqual(h.clients.at(-1).server.args.slice(-4, -2), ['--jobs', '2']);
  await h.ready(); await h.stop();
});

test('proof artefact mode and cache changes restart the actual editor authority', async () => {
  const settings = {};
  const h = harness(settings); await h.ready(); await h.tick();
  h.vscode.window.showInformationMessage = async (_message, ...items) => items[0];
  settings.artefacts = 'off';
  h.handlers.configuration({ affectsConfiguration: name => name === 'graded.artefacts' });
  await h.tick(); await h.tick();
  assert.equal(h.clients[0].stopped, true);
  assert.deepEqual([...h.clients.at(-1).server.args.slice(-2)], ['--artefacts', 'off']);
  await h.ready();
  settings.artefacts = 'cache';
  h.handlers.configuration({ affectsConfiguration: name => name === 'graded.artefacts' });
  await h.tick(); await h.tick();
  assert.deepEqual([...h.clients.at(-1).server.args.slice(-2)], ['--artefacts', 'cache']);
  await h.ready();
  settings.artefactCache = '${workspaceFolder}/another cache';
  h.handlers.configuration({ affectsConfiguration: name => name === 'graded.artefactCache' });
  await h.tick(); await h.tick();
  assert.deepEqual([...h.clients.at(-1).server.args.slice(-4)],
    ['--artefacts', 'cache', '--artefact-cache', '/work/another cache']);
  await h.ready(); await h.stop();
});

test('changing theory image policy discards historical verdicts from the previous checker', async () => {
  const settings = { artefacts: 'cache' };
  const h = harness(settings); await h.ready(); await h.tick();
  const library = h.vscode.Uri.parse('file:///work/Lib/A.grd');
  const checked = () => h.clients.at(-1).notifications['graded/theories']({ generation: 1,
    theories: [{ uri: library.toString(), state: 'checked', imports: [] }] });
  checked();
  assert.equal(h.fileDecoration(library).badge, '✓');
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.fileDecoration(library).badge, '✓');
  settings.artefacts = 'off';
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.fileDecoration(library).badge, '·');
  checked();
  settings.artefactCache = 'another-cache';
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.fileDecoration(library).badge, '·');
  await h.stop();
});

test('an untitled theory explains that it is checked once saved beneath the theory root', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const untitled = { document: { uri: h.vscode.Uri.parse('untitled:Untitled-1'), languageId: 'graded', version: 1, lineCount: 1, isClosed: false },
    selection: { active: { line: 0, character: 0 } }, setDecorations() {} };
  h.vscode.window.activeTextEditor = untitled;
  h.handlers.active(untitled); await h.tick();
  assert.equal(h.status.visible, true);
  assert.equal(h.status.text, '$(info) Graded: unsaved');
  assert.match(h.status.tooltip, /Save this one as a \.grd file beneath the theory root/);
  assert.equal(h.status.command, 'workbench.action.files.save');
  assert.equal(h.clients.length, 1);
  await h.stop();
});

test('one key pauses or resumes checking, whichever applies, and a pause of a checked theory is shown', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const { keybindings, menus } = require('../package.json').contributes;
  const [pause, resume] = ['graded.pauseChecking', 'graded.resumeChecking'].map(command => keybindings.find(binding => binding.command === command));
  for (const field of ['key', 'win', 'mac']) assert.equal(pause[field], resume[field]);
  // The two never apply at once, in the keys or in the editor's title menu.
  for (const { when } of [pause, menus['editor/title'].find(({ command }) => command === 'graded.pauseChecking')]) assert.match(when, /!graded\.checkingPaused/);
  const context = () => h.executed.filter(([command, name]) => command === 'setContext' && name === 'graded.checkingPaused').at(-1)?.[2];
  const uri = h.document.uri.toString();
  const client = h.clients[0];
  const ask = async command => { const asked = h.handlers[command](); await h.tick(); client.requests.findLast(({ name }) => name === 'graded/checking').resolve(null); await asked; };
  client.notify({ uri, version: 1, generation: 1, state: 'checked' });
  assert.equal(context(), false);
  await ask('graded.pauseChecking');
  assert.equal(context(), true);
  assert.equal(h.status.text, '$(check) Graded $(debug-pause)');
  assert.deepEqual(h.status.accessibilityInformation, { label: 'Graded: checked; checking is paused' });
  // The verdict sent again says nothing of the pause.
  client.notify({ uri, version: 1, generation: 1, state: 'checked' });
  assert.equal(context(), true);
  await ask('graded.resumeChecking');
  client.notify({ uri, version: 1, generation: 2, state: 'pending' });
  assert.equal(context(), false);
  // The server's own word for a document it holds back counts too.
  client.notify({ uri, version: 1, generation: 2, state: 'paused' });
  assert.equal(context(), true);
  await h.stop();
});

test('stopping a long queue of theories asks first', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const cancelled = () => client.requests.filter(({ name }) => name === 'graded/checkCancel').length;
  client.notifications['graded/checks']({ done: 10, total: 2000 });
  await h.handlers['graded.stopCheckingTheories']();
  assert.equal(cancelled(), 0);
  h.vscode.window.showWarningMessage = async message => { assert.match(message, /1990 theories/); return 'Stop Checking'; };
  const stopping = h.handlers['graded.stopCheckingTheories'](); await h.tick();
  assert.equal(cancelled(), 1);
  client.requests.at(-1).resolve(null);
  await stopping; await h.stop();
});

test('correcting a setting the server could not start with offers to start it', async t => {
  const settings = { jobs: -1 };
  const h = stoppedAfter(t, harness(settings)); await h.tick();
  assert.equal(h.clients.length, 0);
  settings.jobs = 2;
  h.vscode.window.showInformationMessage = async (_message, ...items) => items[0];
  h.handlers.configuration({ affectsConfiguration: name => name === 'graded.jobs' });
  await eventually(h, () => h.clients.length === 1);
  await h.ready();
});

test('server and checking commands say what they need when no theory is open', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.vscode.window.activeTextEditor = undefined;
  h.document.isClosed = true;
  h.handlers.close(h.document);
  await h.handlers['graded.restartServer']();
  for (const command of ['graded.pauseChecking', 'graded.resumeChecking', 'graded.recheck']) await h.handlers[command]();
  assert.deepEqual(h.previews, ['Graded: Open a Graded theory to restart the server that checks it.',
    'Graded: Open a Graded theory to pause its checking.', 'Graded: Open a Graded theory to resume its checking.',
    'Graded: Open a Graded theory to check it again.']);
  assert.equal(h.clients.length, 1);
  assert.equal(h.clients[0].stopped, false);
  await h.stop();
});

test('proof-state navigation leaves VS Code\'s add-cursor keys alone', () => {
  const { keybindings } = require('../package.json').contributes;
  for (const binding of keybindings) {
    for (const key of [binding.key, binding.mac]) {
      assert.doesNotMatch(key, /^(ctrl|cmd)\+alt\+(up|down)$/, binding.command);
    }
  }
});

test('no Windows key is an AltGr chord, which would take a character a layout types with AltGr', () => {
  // Windows reports AltGr as Ctrl+Alt, so a Ctrl+Alt binding swallows, for
  // instance, the "ł" that AltGr+L types on a Polish layout.
  const { keybindings } = require('../package.json').contributes;
  for (const binding of keybindings) {
    assert.doesNotMatch(binding.win ?? binding.key, /(^|\+)ctrl\+(shift\+)?alt\+|(^|\+)alt\+(shift\+)?ctrl\+/, binding.command);
  }
});


/** The line spans of the gutter regions last drawn in [state]'s colour. */
const gutter = h => state => (h.decorations.filter(({ type }) => type.options.gutterIconPath.toString().endsWith(`/${state}.svg`)).at(-1)?.ranges ?? [])
  .map(({ range }) => [range.start.line, range.end.line]);
const command = (start, end, state) => ({ range: { start: { line: start, character: 0 }, end: { line: end, character: 0 } }, state });

test('the gutter is covered by the state of each command, and an edit makes what follows it pending', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  const marked = gutter(h);
  client.notify({ uri, version: 1, generation: 1, state: 'checking' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1,
    commands: [command(1, 2, 'checked'), command(3, 5, 'checking'), command(6, 8, 'pending')] });
  // Each region runs from its command to the next; the first from the top, the last to the end.
  assert.deepEqual(marked('checked'), [[0, 2]]);
  assert.deepEqual(marked('checking'), [[3, 5]]);
  assert.deepEqual(marked('pending'), [[6, 11]]);
  assert.equal(h.status.text, '$(sync~spin) Graded: 1/3');
  // A screen reader hears the state in words, without the icons.
  assert.deepEqual(h.status.accessibilityInformation, { label: 'Graded: 1 of 3 commands checked' });
  assert.equal(h.fileDecoration(h.document.uri).badge, '●');
  h.document.version = 2;
  h.handlers.change({ document: h.document, contentChanges: [{ range: { start: { line: 4, character: 0 }, end: { line: 4, character: 0 } }, text: '\n' }] });
  assert.deepEqual(marked('checked'), [[0, 2]]);
  assert.deepEqual(marked('pending'), [[3, 11]]);
  assert.deepEqual(marked('checking'), []);
  client.notify({ uri, version: 2, generation: 2, state: 'checked' });
  client.notifications['graded/progress']({ uri, version: 2, generation: 2,
    commands: [command(1, 2, 'checked'), command(3, 6, 'checked'), command(7, 9, 'checked')] });
  // A checked theory stays green, drawn as one region rather than one for each command.
  assert.deepEqual(marked('checked'), [[0, 11]]);
  for (const state of ['checking', 'pending', 'failed', 'blocked']) assert.deepEqual(marked(state), []);
  assert.equal(h.status.text, '$(check) Graded');
  assert.deepEqual(h.status.accessibilityInformation, { label: 'Graded: checked' });
  assert.equal(h.fileDecoration(h.document.uri).badge, '✓');
  await h.stop();
});

test('gutter states persist through repeated reports, editor switches and saves, then turn pending for a recheck', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  const marked = gutter(h);
  client.notify({ uri, version: 1, generation: 1, state: 'checked' });
  const settled = { uri, version: 1, generation: 1, commands: [command(1, 2, 'checked'), command(4, 6, 'checked')] };
  for (let i = 0; i < 3; ++i) client.notifications['graded/progress'](settled);
  assert.deepEqual(marked('checked'), [[0, 11]]);
  // Another editor, then back; the visible editors change; the document is saved.
  const other = { document: { uri: h.vscode.Uri.parse('file:///work/Notes.txt'), languageId: 'plaintext', version: 1, lineCount: 3 },
    setDecorations: () => assert.fail('only Graded editors are decorated') };
  h.handlers.active(other); h.handlers.active(h.editor); h.handlers.visible([h.editor]);
  h.handlers.change({ document: h.document, contentChanges: [] });
  await h.tick();
  assert.deepEqual(marked('checked'), [[0, 11]]);
  assert.equal(h.status.text, '$(check) Graded');
  // An import changed: the same text and every old command verdict wait to be checked again.
  client.notify({ uri, version: 1, generation: 2, state: 'pending' });
  assert.deepEqual(marked('checked'), []);
  assert.deepEqual(marked('pending'), [[0, 11]]);
  // The explorer keeps the last verdict while the theory is checked again.
  assert.equal(h.fileDecoration(h.document.uri).badge, '✓');
  assert.equal(h.fileDecoration(h.document.uri).tooltip, 'Graded: checked; checking it again');
  client.notify({ uri, version: 1, generation: 2, state: 'checking' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 2, commands: [command(1, 2, 'checked'), command(4, 6, 'checking')] });
  assert.deepEqual(marked('checked'), [[0, 3]]);
  assert.deepEqual(marked('checking'), [[4, 11]]);
  await h.stop();
});

test('moving the cursor redraws nothing, and typing reads the text only once a verdict is reached', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  client.notify({ uri, version: 1, generation: 1, state: 'checked' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1, commands: [command(1, 2, 'checked')] });
  const drawn = h.decorations.length;
  const tooltip = h.status.tooltip;
  for (let i = 0; i < 5; ++i) h.handlers.selection({ textEditor: h.editor });
  assert.equal(h.decorations.length, drawn);
  assert.equal(h.status.tooltip, tooltip);
  let reads = 0;
  const getText = h.document.getText;
  h.document.getText = range => { if (range === undefined) ++reads; return getText(range); };
  for (let version = 2; version < 6; ++version) {
    h.document.version = version;
    h.handlers.change({ document: h.document, contentChanges: [{ range: { start: { line: 9, character: 0 }, end: { line: 9, character: 0 } }, text: 'x' }] });
  }
  assert.equal(reads, 0);
  client.notify({ uri, version: 5, generation: 5, state: 'checked' });
  assert.equal(reads, 1);
  await h.stop();
});

test('typing keeps the commands before the edit green and the explorer mark steady', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  const marked = gutter(h);
  client.notify({ uri, version: 1, generation: 1, state: 'checked' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1,
    commands: [command(1, 2, 'checked'), command(4, 5, 'checked'), command(7, 8, 'checked')] });
  h.redrawn();
  for (let version = 2; version <= 4; ++version) {
    h.document.version = version;
    h.handlers.change({ document: h.document, contentChanges: [{ range: { start: { line: 7, character: 0 }, end: { line: 7, character: 0 } }, text: 'x' }] });
    // The server's new generation for the edit leaves what the edit did not touch as it was.
    client.notify({ uri, version, generation: version, state: 'pending' });
    assert.deepEqual(marked('checked'), [[0, 6]]);
    assert.deepEqual(marked('pending'), [[7, 11]]);
    client.notify({ uri, version, generation: version, state: 'checking' });
    assert.equal(h.fileDecoration(h.document.uri).badge, '✓');
  }
  // Nothing above the file was redrawn: the state its folders show never changed.
  assert.deepEqual([...new Set(h.redrawn())], [uri]);
  await h.stop();
});

test('typing redraws an explorer mark only when it changes', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  client.notify({ uri, version: 1, generation: 1, state: 'checked' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1, commands: [command(1, 2, 'checked')] });
  h.redrawn();
  const type = version => {
    h.document.version = version;
    h.handlers.change({ document: h.document, contentChanges: [{ range: { start: { line: 9, character: 0 }, end: { line: 9, character: 0 } }, text: 'x' }] });
  };
  // The first keystroke turns the mark's tooltip to "checking it again"; the rest leave it as it is.
  type(2);
  assert.deepEqual(h.redrawn(), [uri]);
  for (let version = 3; version < 8; ++version) type(version);
  assert.deepEqual(h.redrawn(), []);
  assert.equal(h.fileDecoration(h.document.uri).tooltip, 'Graded: checked; checking it again');
  await h.stop();
});

test('nothing is shown as running once a check is paused or its server has stopped', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  const uri = h.document.uri.toString();
  const marked = gutter(h);
  client.notify({ uri, version: 1, generation: 1, state: 'checking' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1,
    commands: [command(1, 2, 'checked'), command(4, 5, 'checking'), command(7, 8, 'pending')] });
  // Pausing mid-check: the server reports the state, and cancels without further progress.
  client.notify({ uri, version: 1, generation: 1, state: 'paused' });
  assert.deepEqual(marked('checking'), []);
  assert.deepEqual(marked('pending'), []);
  assert.deepEqual(marked('paused'), [[4, 11]]);
  assert.equal(h.fileDecoration(h.document.uri).badge, '‖');
  client.notify({ uri, version: 1, generation: 2, state: 'checking' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 2,
    commands: [command(1, 2, 'checked'), command(4, 5, 'checking'), command(7, 8, 'pending')] });
  client.notifications['graded/theories']({ generation: 2, theories: [{ uri: 'file:///work/Lib/A.grd', state: 'checked', imports: [] }] });
  // The server crashes and is restarted: what it was checking has stopped, and its verdicts are unconfirmed.
  client.changeState({ oldState: h.State.Running, newState: h.State.Starting });
  assert.deepEqual(marked('checking'), []);
  assert.deepEqual(marked('stopped'), [[4, 11]]);
  assert.deepEqual(marked('checked'), [[0, 3]]);
  assert.equal(h.fileDecoration(h.document.uri).badge, '◌');
  assert.match(h.fileDecoration(h.document.uri).tooltip, /server stopped/);
  const library = h.fileDecoration(h.vscode.Uri.parse('file:///work/Lib/A.grd'));
  assert.equal(library.badge, '✓');
  assert.match(library.tooltip, /not yet confirmed/);
  await h.stop();
});

test('a failure is red from its command on, and the commands it stopped are marked as blocked', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  const marked = gutter(h);
  client.notify({ uri, version: 1, generation: 1, state: 'failed' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1, commands: [
    command(1, 1, 'checked'), command(5, 7, 'failed'), command(9, 10, 'pending')] });
  assert.deepEqual(marked('checked'), [[0, 4]]);
  assert.deepEqual(marked('failed'), [[5, 8]]);
  assert.deepEqual(marked('blocked'), [[9, 11]]);
  assert.equal(h.status.text, '$(error) Graded: failed at line 6');
  assert.equal(h.fileDecoration(h.document.uri).badge, '✗');
  // Progress for a version the editor no longer has is ignored.
  client.notifications['graded/progress']({ uri, version: 7, generation: 1, commands: [] });
  assert.equal(h.status.text, '$(error) Graded: failed at line 6');
  assert.deepEqual(marked('failed'), [[5, 8]]);
  await h.stop();
});

test('checking states survive a new generation and a server restart', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  const uri = h.document.uri.toString();
  client.notify({ uri, version: 1, generation: 1, state: 'failed' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1, commands: [command(5, 7, 'failed')] });
  client.notifications['graded/theories']({ generation: 1, theories: [{ uri: 'file:///work/Lib/A.grd', state: 'checked', imports: [] }] });
  // Another theory in the folder is edited: a new generation, nothing new about this one.
  client.notify({ uri: 'file:///work/Other.grd', version: 1, generation: 2, state: 'pending' });
  assert.equal(h.status.text, '$(error) Graded: failed at line 6');
  assert.equal(h.fileDecoration(h.document.uri).badge, '✗');
  client.changeState({ oldState: h.State.Running, newState: h.State.Starting });
  assert.equal(h.fileDecoration(h.document.uri).badge, '✗');
  assert.equal(h.fileDecoration(h.vscode.Uri.parse('file:///work/Lib/A.grd')).badge, '✓');
  assert.deepEqual(gutter(h)('failed'), [[0, 11]]);
  await h.stop();
});

test('a server restarted after a crash, counting generations from zero, updates the gutter and explorer', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  const uri = h.document.uri.toString();
  client.notify({ uri, version: 1, generation: 40, state: 'checked' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 40, commands: [command(1, 2, 'checked'), command(4, 6, 'checked')] });
  client.changeState({ oldState: h.State.Running, newState: h.State.Starting });
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  client.notify({ uri, version: 1, generation: 1, state: 'checking' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1, commands: [command(1, 2, 'checked'), command(4, 6, 'failed')] });
  client.notify({ uri, version: 1, generation: 1, state: 'failed' });
  assert.deepEqual(gutter(h)('failed'), [[4, 11]]);
  assert.equal(h.fileDecoration(h.document.uri).badge, '✗');
  assert.equal(h.status.text, '$(error) Graded: failed at line 5');
  await h.stop();
});

test('a rebuilt server discards the verdicts of the one it replaces, whether restarted by hand or after a crash', async () => {
  const directory = fs.mkdtempSync(path.join(require('node:os').tmpdir(), 'graded-checker-'));
  const server = path.join(directory, 'graded_lsp');
  fs.writeFileSync(server, 'old build');
  const h = harness({ serverPath: server }); await h.ready(); await h.tick();
  const library = h.vscode.Uri.parse('file:///work/Lib/A.grd');
  const report = client => {
    client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
    client.notifications['graded/theories']({ generation: 1, theories: [{ uri: library.toString(), state: 'checked', imports: [] }] });
  };
  report(h.clients[0]);
  // The same build restarted keeps what it decided.
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.fileDecoration(library).badge, '✓');
  fs.writeFileSync(server, 'a new build');
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.fileDecoration(library).badge, '·');
  report(h.clients.at(-1));
  assert.equal(h.fileDecoration(library).badge, '✓');
  // The language client restarts a crashed server from the same path, which may hold another build.
  fs.writeFileSync(server, 'a third, larger build');
  h.clients.at(-1).changeState({ oldState: h.State.Running, newState: h.State.Starting });
  h.clients.at(-1).changeState({ oldState: h.State.Starting, newState: h.State.Running });
  assert.equal(h.fileDecoration(library).badge, '·');
  await h.stop();
  fs.rmSync(directory, { recursive: true });
});

test('checking states last across a window in the storage directory, and the old memento is cleared', async () => {
  const storage = fs.mkdtempSync(path.join(require('node:os').tmpdir(), 'graded-store-'));
  const theory = path.join(storage, 'A.grd');
  fs.writeFileSync(theory, 'theory A where\n');
  const server = path.join(storage, 'graded_lsp');
  fs.writeFileSync(server, 'build');
  const workspaceMemory = new Map([['graded.checking', { theories: {} }]]);
  const uri = `file://${theory}`;
  const first = harness({ serverPath: server }, { storage, workspaceMemory }); await first.ready(); await first.tick();
  assert.equal(workspaceMemory.has('graded.checking'), false);
  first.vscode.workspace.getWorkspaceFolder = () => first.vscode.workspace.workspaceFolders[0];
  first.clients[0].notifications['graded/theories']({ generation: 1, theories: [{ uri, state: 'checked', imports: [] }] });
  await first.stop();
  assert.ok(fs.existsSync(path.join(storage, 'checking.json')));
  const second = harness({ serverPath: server }, { storage }); await second.ready(); await second.tick(); await second.api.restored;
  assert.equal(second.api.checking().fileState(uri), 'checked');
  await second.stop();
  fs.rmSync(storage, { recursive: true });
});

test('a server found on PATH is identified by the file found, so rebuilding it discards its verdicts', async t => {
  const directory = fs.mkdtempSync(path.join(require('node:os').tmpdir(), 'graded-checker-'));
  const server = path.join(directory, 'path_graded_lsp');
  fs.writeFileSync(server, 'old build', { mode: 0o755 });
  const searched = process.env.PATH;
  process.env.PATH = directory;
  t.after(() => { process.env.PATH = searched; fs.rmSync(directory, { recursive: true }); });
  const h = harness({ serverPath: 'path_graded_lsp' }); await h.ready(); await h.tick();
  const library = h.vscode.Uri.parse('file:///work/Lib/A.grd');
  h.clients[0].notifications['graded/theories']({ generation: 1, theories: [{ uri: library.toString(), state: 'checked', imports: [] }] });
  assert.equal(h.fileDecoration(library).badge, '✓');
  fs.writeFileSync(server, 'a new, larger build');
  await h.handlers.restart(); await h.ready(); await h.tick();
  assert.equal(h.fileDecoration(library).badge, '·');
  await h.stop();
});

test('the explorer marks every theory the server reports, open or not, and each folder by what it holds', async () => {
  const h = harness({}, { files: ['file:///work/Lib/Unread.grd'] }); await h.ready(); await h.tick();
  const client = h.clients[0];
  const file = value => h.fileDecoration(h.vscode.Uri.parse(value));
  client.notifications['graded/theories']({ generation: 1, theories: [
    { uri: 'file:///work/Lib/A.grd', state: 'checked', imports: [] },
    { uri: 'file:///work/Lib/B.grd', state: 'checked', imports: ['file:///work/Lib/A.grd'] },
    { uri: 'file:///work/Lib/Deep/C.grd', state: 'failed', imports: [] }] });
  assert.equal(file('file:///work/Lib/A.grd').badge, '✓');
  assert.equal(file('file:///work/Lib/Deep/C.grd').badge, '✗');
  assert.equal(file('file:///work/Lib/Unread.grd').badge, '·');
  assert.equal(file('file:///work/Lib/Unread.grd').tooltip, 'Graded: not yet checked');
  assert.equal(file('file:///work/Lib').badge, '✗');
  assert.equal(file('file:///work/Lib/Deep').badge, '✗');
  client.notifications['graded/theories']({ generation: 2, theories: [
    { uri: 'file:///work/Lib/Deep/C.grd', state: 'checked', imports: [] },
    { uri: 'file:///work/Lib/A.grd', state: 'checking', imports: [] }] });
  assert.equal(file('file:///work/Lib').badge, '●');
  client.notifications['graded/theories']({ generation: 3, theories: [{ uri: 'file:///work/Lib/A.grd', state: 'checked', imports: [] },
    { uri: 'file:///work/Lib/Unread.grd', state: 'checked', imports: [] }] });
  assert.equal(file('file:///work/Lib').badge, '✓');
  // A theory the server no longer vouches for is unchecked, and its folder no longer all checked.
  client.notifications['graded/theories']({ generation: 4, theories: [{ uri: 'file:///work/Lib/B.grd', state: 'unchecked', imports: [] }] });
  assert.equal(file('file:///work/Lib/B.grd').badge, '·');
  assert.equal(file('file:///work/Lib'), undefined);
  // An outdated theory keeps its verdict, greyed, and says which import changed.
  client.notifications['graded/theories']({ generation: 5, theories: [{ uri: 'file:///work/Lib/B.grd', state: 'outdated',
    verdict: 'checked', changed: 'file:///work/Lib/A.grd', imports: ['file:///work/Lib/A.grd'] }] });
  const outdated = file('file:///work/Lib/B.grd');
  assert.deepEqual([outdated.badge, outdated.color.id], ['✓?', 'disabledForeground']);
  assert.match(outdated.tooltip, /outdated\. It checked, but Lib\/A\.grd has changed since/);
  assert.equal(file('file:///work/Lib').tooltip, 'Graded: every theory checked, but some are outdated');
  await h.stop();
});

test('the explorer marks only theories beneath the theory root, and redraws a folder only when what it shows changes', async () => {
  const h = harness({ theoryRoot: 'theories' }, { files: ['file:///work/theories/Lib/A.grd', 'file:///work/theories/Lib/B.grd',
    'file:///work/theories/.git/Lib/C.grd', 'file:///work/theories/lower/D.grd', 'file:///work/Elsewhere/E.grd'] });
  await h.ready(); await h.tick();
  const file = value => h.fileDecoration(h.vscode.Uri.parse(value));
  assert.equal(file('file:///work/theories/Lib/A.grd').badge, '·');
  for (const outside of ['file:///work/theories/.git/Lib/C.grd', 'file:///work/theories/lower/D.grd', 'file:///work/Elsewhere/E.grd',
    'file:///work/theories/.git', 'file:///work/Elsewhere']) assert.equal(file(outside), undefined, outside);
  h.redrawn();
  const client = h.clients[0];
  client.notifications['graded/theories']({ generation: 1, theories: [{ uri: 'file:///work/theories/Lib/A.grd', state: 'checked', imports: [] }] });
  // One theory of two checked: the folders above show nothing still, so only the file is redrawn.
  assert.deepEqual(h.redrawn(), ['file:///work/theories/Lib/A.grd']);
  client.notifications['graded/theories']({ generation: 2, theories: [{ uri: 'file:///work/theories/Lib/B.grd', state: 'checked', imports: [] }] });
  assert.deepEqual(h.redrawn().sort(), ['file:///work', 'file:///work/theories', 'file:///work/theories/Lib',
    'file:///work/theories/Lib/B.grd']);
  assert.equal(file('file:///work/theories/Lib').badge, '✓');
  assert.equal(file('file:///work').badge, '✓');
  // A file created or deleted beneath the root is tracked as it comes and goes.
  const watcher = h.watchers.find(each => typeof each.pattern?.root !== 'string');
  watcher.events.Create(h.vscode.Uri.parse('file:///work/theories/Lib/New.grd'));
  assert.equal(file('file:///work/theories/Lib/New.grd').badge, '·');
  assert.equal(file('file:///work/theories/Lib'), undefined);
  watcher.events.Delete(h.vscode.Uri.parse('file:///work/theories/Lib/New.grd'));
  assert.equal(file('file:///work/theories/Lib/New.grd'), undefined);
  assert.equal(file('file:///work/theories/Lib').badge, '✓');
  await h.stop();
});

test('a theory never checked, or whose check crashed, says why in the status bar and the gutter', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  const hovers = state => (h.decorations.filter(({ type }) => type.options.gutterIconPath.toString().endsWith(`/${state}.svg`)).at(-1)?.ranges ?? [])
    .map(({ hoverMessage }) => hoverMessage);
  const held = 'This file is outside the theory root, so it has no theory name.';
  client.notify({ uri, version: 1, generation: 1, state: 'failed', reason: { kind: 'held', message: held } });
  h.handlers.active(h.editor);
  assert.equal(h.status.text, '$(circle-slash) Graded: not checked');
  assert.match(h.status.tooltip.value, /^This file is outside the theory root, so it has no theory name\\\./);
  assert.deepEqual(hovers('failed'), [held]);
  const crashed = 'Checking stopped because the stack was exhausted.';
  client.notify({ uri, version: 1, generation: 2, state: 'failed', reason: { kind: 'crashed', message: crashed } });
  h.handlers.active(h.editor);
  assert.equal(h.status.text, '$(bug) Graded: checking stopped');
  assert.deepEqual(hovers('failed'), [crashed]);
  // A proof that fails is the diagnostics' to explain; the commands after it say why they were not checked.
  client.notify({ uri, version: 1, generation: 3, state: 'failed' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 3,
    commands: [command(1, 2, 'checked'), command(4, 5, 'failed'), command(7, 8, 'pending')] });
  h.handlers.active(h.editor);
  assert.equal(h.status.text, '$(error) Graded: failed at line 5');
  assert.deepEqual(hovers('failed'), [undefined]);
  assert.deepEqual(hovers('blocked'), ['Not checked, since the command at line 5 failed.']);
  await h.stop();
});

test('a directory moved beneath the theory root takes its theories with it', async () => {
  const h = harness({ theoryRoot: 'theories' }, { files: ['file:///work/theories/Lib/A.grd', 'file:///work/theories/Lib/Deep/B.grd'] });
  await h.ready(); await h.tick();
  const file = value => h.fileDecoration(h.vscode.Uri.parse(value));
  h.clients[0].notifications['graded/theories']({ generation: 1, theories: [
    { uri: 'file:///work/theories/Lib/A.grd', state: 'checked', imports: [] },
    { uri: 'file:///work/theories/Lib/Deep/B.grd', state: 'checked', imports: [] }] });
  assert.equal(file('file:///work/theories').badge, '✓');
  // A move is reported once for the directory, as a deletion and a creation.
  h.files.splice(0, h.files.length, 'file:///work/theories/Moved/A.grd', 'file:///work/theories/Moved/Deep/B.grd');
  const directories = h.watchers.filter(each => each.pattern?.pattern === '**').at(-1);
  directories.events.Delete(h.vscode.Uri.parse('file:///work/theories/Lib'));
  directories.events.Create(h.vscode.Uri.parse('file:///work/theories/Moved'));
  await h.tick();
  for (const gone of ['file:///work/theories/Lib/A.grd', 'file:///work/theories/Lib/Deep/B.grd', 'file:///work/theories/Lib'])
    assert.equal(file(gone), undefined, gone);
  // The moved theories are not yet checked where they now are.
  assert.equal(file('file:///work/theories/Moved/Deep/B.grd').badge, '·');
  assert.equal(file('file:///work/theories/Moved'), undefined);
  // A directory that cannot hold theories is not searched, and deleting it forgets nothing.
  h.files.push('file:///work/theories/.cache/C.grd');
  directories.events.Create(h.vscode.Uri.parse('file:///work/theories/.cache'));
  directories.events.Delete(h.vscode.Uri.parse('file:///work/theories/Mov'));
  await h.tick();
  assert.equal(file('file:///work/theories/.cache/C.grd'), undefined);
  assert.equal(file('file:///work/theories/Moved/A.grd').badge, '·');
  await h.stop();
});

test('closing a checked theory keeps its mark, and opening its text again restores its gutter', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  client.notify({ uri, version: 1, generation: 1, state: 'checked' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 1, commands: [command(1, 2, 'checked'), command(4, 6, 'checked')] });
  client.notifications['graded/theories']({ generation: 1, theories: [{ uri, state: 'checked', imports: [] }] });
  h.handlers.close(h.document);
  assert.equal(h.fileDecoration(h.document.uri).badge, '✓');
  h.handlers.opened(h.document);
  assert.deepEqual(gutter(h)('checked'), [[0, 11]]);
  // The server queues it again: an old green result must not survive the new generation.
  client.notify({ uri, version: 1, generation: 2, state: 'pending' });
  assert.deepEqual(gutter(h)('checked'), []);
  assert.deepEqual(gutter(h)('pending'), [[0, 11]]);
  await h.stop();
});

test('late notifications from an older generation cannot replace current progress', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const client = h.clients[0];
  const uri = h.document.uri.toString();
  client.notify({ uri, version: 1, generation: 3, state: 'checking' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 3,
    commands: [command(1, 2, 'checked'), command(4, 6, 'checking')] });
  client.notifications['graded/theories']({ generation: 3, theories: [{ uri, state: 'checking', imports: [] }] });
  client.notify({ uri, version: 1, generation: 2, state: 'failed' });
  client.notifications['graded/progress']({ uri, version: 1, generation: 2,
    commands: [command(1, 2, 'failed')] });
  client.notifications['graded/theories']({ generation: 2, theories: [{ uri, state: 'failed', imports: [] }] });
  assert.equal(h.status.text, '$(sync~spin) Graded: 1/2');
  assert.deepEqual(gutter(h)('failed'), []);
  assert.deepEqual(gutter(h)('checking'), [[4, 11]]);
  assert.equal(h.fileDecoration(h.document.uri).badge, '●');
  await h.stop();
});

test('Cmd+Click on a name in a goal opens its declaration in the editor group', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const goals = h.goals();
  const before = h.clients[0].requests.length;
  for (const message of [{ type: 'entity', kind: 'shell', name: 'x' }, { type: 'entity', kind: 'constant', name: '' }]) goals.receive(message);
  await h.tick();
  assert.equal(h.clients[0].requests.length, before);
  goals.receive({ type: 'entity', kind: 'constant', name: 'A.f' }); await h.tick();
  const request = h.clients[0].requests.at(-1);
  assert.equal(request.name, 'graded/definition');
  assert.deepEqual(plain(request.params), { textDocument: { uri: h.document.uri.toString() }, kind: 'constant', name: 'A.f' });
  request.resolve([{ uri: 'file:///work/A.grd', range: { start: { line: 4, character: 0 }, end: { line: 6, character: 3 } } }]);
  await h.tick();
  assert.equal(h.shown.at(-1).target.toString(), 'file:///work/A.grd');
  assert.equal(h.shown.at(-1).options.viewColumn, 1);
  await h.stop();
});

test('hovering a declaration in a view shows its documentation', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  const library = h.library();
  library.receive({ type: 'documentation', id: 3, kind: 'fact', name: 'A.g' }); await h.tick();
  const request = h.clients[0].requests.at(-1);
  assert.equal(request.name, 'graded/documentation');
  request.resolve({ kind: 'markdown', value: '```graded\ntheorem A.g:\n  p ⟶ q  [C]\n```\n\n---\n\nSee [`h`](graded:fact/A.h).' });
  await h.tick(); await h.tick();
  const posted = library.messages.find(message => message.type === 'documentation');
  assert.equal(posted.id, 3);
  // The signature goes to the view to set as terms, apart from the documentation.
  assert.deepEqual(posted.html.signature, { keyword: 'theorem', statements: [{ text: 'p ⟶ q', grade: 'C' }] });
  assert.doesNotMatch(posted.html.text, /theorem|---/);
  // Without VS Code's Markdown renderer the text is shown, with links the view can follow.
  assert.match(posted.html.text, /\]\(graded-entity:fact\/A\.h\)/);
  await h.stop();
});

test('rendered documentation carries the terms its code spans parse as, unless the server gives malformed ones', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.reply(h.clients[0].requests[0]); await h.tick();
  h.vscode.commands.executeCommand = async (name, markdown) => name === 'markdown.api.render' ? `<p>${markdown}</p>` : undefined;
  const library = h.library();
  const value = '```graded\nc : nat\n```\n\n---\n\nSee `c + 1` and `(`.';
  const parsed = { text: 'c + 1', spans: [{ start: 0, end: 1, token: 'function', entity: { kind: 'constant', name: 'A.c' } }] };
  const posted = async (id, codeSpans) => {
    library.receive({ type: 'documentation', id, kind: 'constant', name: 'A.c' }); await h.tick();
    h.clients[0].requests.at(-1).resolve({ kind: 'markdown', value, codeSpans });
    await h.tick(); await h.tick();
    return library.messages.find(message => message.type === 'documentation' && message.id === id).html;
  };
  const rendered = await posted(1, [parsed, null]);
  assert.match(rendered.html, /^<p>See `c \+ 1`/);
  assert.deepEqual(plain(rendered.codeSpans), [parsed, null]);
  // A span reaching past its text, or entries that are not terms, are dropped and the code shown as written.
  assert.deepEqual(plain((await posted(2, [{ ...parsed, spans: [{ ...parsed.spans[0], end: 9 }] }, null])).codeSpans), []);
  assert.deepEqual(plain((await posted(3, 'c + 1')).codeSpans), []);
  await h.stop();
});

test('Search Theorems opens the Library with the name at the cursor', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const library = h.library();
  await h.handlers['graded.searchTheorems']();
  assert.equal(library.messages.at(-1).prefilled.query, 'add_comm');
  const serial = library.messages.at(-1).prefilled.serial;
  await h.handlers['graded.searchTheorems']();
  assert.ok(library.messages.at(-1).prefilled.serial > serial);
  await h.stop();
});

test('a symbol goes in at every cursor of the theory and is remembered as recent', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const symbols = h.symbols();
  symbols.receive({ type: 'insert', symbol: '∀' }); await h.tick();
  await h.handlers['graded.insertSymbol']('⇒');
  assert.deepEqual(h.inserted.map(({ text }) => text), ['∀', '⇒']);
  assert.deepEqual(h.memory.get('graded.recentSymbols'), ['⇒', '∀']);
  assert.equal(h.clients[0].requests.filter(request => request.name === 'graded/syntax').length, 0);
  assert.deepEqual(symbols.messages.at(-1).recent, ['⇒', '∀']);
  // The palette never changes: a page is sent it once, when it loads, and never with a state.
  assert.ok(symbols.messages.every(message => message.type !== 'state' || !('categories' in message || 'symbols' in message)));
  const before = symbols.messages.length;
  symbols.receive({ type: 'ready' });
  const [palette, state] = symbols.messages.slice(before);
  assert.equal(palette.type, 'palette');
  assert.ok(palette.categories.some(({ category }) => category === 'Logic'));
  assert.equal(state.type, 'state');
  await h.handlers['graded.insertSymbol']('x'.repeat(40));
  assert.equal(h.inserted.length, 2);
  // An insertion returns the focus to the theory, unless the view asks to keep it.
  assert.deepEqual(h.shown.splice(0).map(({ options }) => options.preserveFocus), [false, false]);
  symbols.receive({ type: 'insert', symbol: '∃', stay: true }); await h.tick();
  assert.equal(h.inserted.at(-1).text, '∃');
  assert.deepEqual(h.shown.map(({ options }) => options.preserveFocus), [true]);
  // From the Command Palette a symbol is chosen by its name or an abbreviation.
  let offered;
  h.vscode.window.showQuickPick = async (items, options) => {
    offered = options;
    return items.find(item => item.description.split(' ').includes('\\forall'));
  };
  await h.handlers['graded.insertSymbol']();
  assert.equal(offered.matchOnDescription, true);
  assert.equal(h.inserted.at(-1).text, '∀');
  const inserted = h.inserted.length;
  h.vscode.window.showQuickPick = async () => undefined;
  await h.handlers['graded.insertSymbol']();
  assert.equal(h.inserted.length, inserted, 'dismissing the choice inserts nothing');
  await h.stop();
});

test('a malformed proof reply is not displayed', async () => {
  const h = harness(); await h.ready(); await h.tick();
  h.clients[0].requests[0].resolve({ uri: h.document.uri.toString(), version: 1, generation: 1, state: 'checked',
    goals: [{ ...goal('T'), conclusion: 'plain text, not a term' }], observations: [] });
  await h.tick();
  assert.equal(h.goals().messages.at(-1).current, undefined);
  assert.ok(h.output.lines.some(line => line.includes('malformed')));
  assert.match(h.goals().messages.at(-1).failure, /cannot read/);
  await h.stop();
});

test('a proof state that cannot be read is said to have failed, until asking again reads it', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const goals = h.goals();
  h.clients[0].requests[0].reject(new Error('Internal error')); await h.tick();
  assert.match(goals.messages.at(-1).failure, /could not be read: Internal error/);
  goals.receive({ type: 'retry' }); await h.tick(); await h.tick();
  const again = h.clients[0].requests.filter(request => request.name === 'graded/goals').at(-1);
  assert.notEqual(again, h.clients[0].requests[0]);
  again.resolve({ uri: h.document.uri.toString(), version: 1, generation: 1, state: 'checked', goals: [], observations: [] }); await h.tick();
  assert.equal(goals.messages.at(-1).failure, undefined);
  goals.receive({ type: 'showOutput' });
  assert.equal(h.output.shown, true);
  await h.stop();
});

test('the notation in scope is read only when the Symbols view asks for it', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const symbols = h.symbols();
  h.handlers.selection({ textEditor: h.editor }); await h.tick();
  assert.equal(h.clients[0].requests.filter(request => request.name === 'graded/syntax').length, 0);
  symbols.receive({ type: 'notation' }); await h.tick();
  const request = h.clients[0].requests.find(request => request.name === 'graded/syntax');
  assert.ok(request);
  request.resolve([{ name: 'Foundation.universal', kind: 'notation', text: 'binder "∀"' }]); await h.tick();
  assert.equal(symbols.messages.at(-1).notation.entries.length, 1);
  await h.stop();
});

test('notation that cannot be read is said to have failed, with the output a click away', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const symbols = h.symbols();
  for (const answer of [request => request.reject(new Error('Internal error')), request => request.resolve({ entries: [] })]) {
    symbols.receive({ type: 'notation' }); await h.tick();
    answer(h.clients[0].requests.filter(request => request.name === 'graded/syntax').at(-1)); await h.tick();
    const { notation } = symbols.messages.at(-1);
    assert.equal(notation.entries, undefined);
    assert.match(notation.failure, /Internal error|not a list/);
  }
  // Asking again reads it again.
  symbols.receive({ type: 'notation' }); await h.tick();
  h.clients[0].requests.filter(request => request.name === 'graded/syntax').at(-1).resolve([{ name: 'again' }]); await h.tick();
  assert.equal(symbols.messages.at(-1).notation.entries[0].name, 'again');
  symbols.receive({ type: 'showOutput' });
  assert.equal(h.output.shown, true);
  await h.stop();
});

test('notation refreshes after import invalidation and ignores old replies', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const symbols = h.symbols();
  symbols.receive({ type: 'notation' }); await h.tick();
  const old = h.clients[0].requests.find(request => request.name === 'graded/syntax');
  h.clients[0].notify({ uri: 'file:///work/Import.grd', version: 1, generation: 2, state: 'checked' });
  await h.tick();
  assert.equal(symbols.messages.at(-1).notation, undefined);
  symbols.receive({ type: 'notation' }); await h.tick();
  const fresh = h.clients[0].requests.filter(request => request.name === 'graded/syntax').at(-1);
  assert.notEqual(fresh, old);
  fresh.resolve([{ name: 'new' }]); await h.tick();
  old.resolve([{ name: 'old' }]); await h.tick();
  assert.equal(symbols.messages.at(-1).notation.entries[0].name, 'new');
  await h.stop();
});

test('an edit keeps the notation listing, marked stale, until the new one arrives', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const symbols = h.symbols();
  symbols.receive({ type: 'notation' }); await h.tick();
  h.clients[0].requests.find(request => request.name === 'graded/syntax').resolve([{ name: 'before' }]); await h.tick();
  h.document.version = 2;
  h.handlers.change({ document: h.document, contentChanges: [{ range: { start: { line: 9, character: 0 }, end: { line: 9, character: 0 } }, text: 'x' }] });
  h.clients[0].notify({ uri: h.document.uri.toString(), version: 2, generation: 2, state: 'pending' });
  await h.tick();
  assert.deepEqual(symbols.messages.at(-1).notation, { at: symbols.messages.at(-1).notation.at, entries: [{ name: 'before' }], stale: true });
  symbols.receive({ type: 'notation' }); await h.tick();
  h.clients[0].requests.filter(request => request.name === 'graded/syntax').at(-1).resolve([{ name: 'after' }]); await h.tick();
  assert.deepEqual(symbols.messages.at(-1).notation.entries, [{ name: 'after' }]);
  assert.equal(symbols.messages.at(-1).notation.stale, undefined);
  await h.stop();
});

test('notation refreshes at a different column on the same line', async () => {
  const h = harness(); await h.ready(); await h.tick();
  const symbols = h.symbols();
  symbols.receive({ type: 'notation' }); await h.tick();
  const first = h.clients[0].requests.find(request => request.name === 'graded/syntax');
  first.resolve([{ name: 'first' }]); await h.tick();
  h.editor.selection.active = { line: 3, character: 8 };
  h.handlers.selection({ textEditor: h.editor }); await h.tick();
  const proof = h.clients[0].requests.filter(request => request.name === 'graded/goals').at(-1);
  proof.resolve({ uri: h.document.uri.toString(), version: 1, generation: 1, state: 'pending', goals: [], observations: [] });
  await h.tick();
  const next = h.clients[0].requests.filter(request => request.name === 'graded/syntax').at(-1);
  assert.notEqual(next, first);
  assert.equal(next.params.position.character, 8);
  next.resolve([{ name: 'second' }]); await h.tick();
  assert.equal(symbols.messages.at(-1).notation.entries[0].name, 'second');
  await h.stop();
});

test('notation retries an unavailable server and refreshes after a restart', async () => {
  const h = harness();
  h.clients[0].starting.reject(new Error('unavailable')); await h.tick();
  const symbols = h.symbols();
  symbols.receive({ type: 'notation' }); await h.tick();
  assert.equal(h.clients[0].requests.filter(request => request.name === 'graded/syntax').length, 0);
  await h.handlers.restart(); await h.ready(); await h.tick();
  symbols.receive({ type: 'notation' }); await h.tick();
  const client = h.clients.at(-1);
  const first = client.requests.find(request => request.name === 'graded/syntax');
  assert.ok(first);
  first.resolve([{ name: 'first' }]); await h.tick();
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running });
  client.changeState({ oldState: h.State.Running, newState: h.State.Starting });
  // The listing stays, marked stale, until the restarted server gives another.
  assert.deepEqual(symbols.messages.at(-1).notation.entries, [{ name: 'first' }]);
  assert.equal(symbols.messages.at(-1).notation.stale, true);
  client.changeState({ oldState: h.State.Starting, newState: h.State.Running }); await h.tick();
  symbols.receive({ type: 'notation' }); await h.tick();
  const next = client.requests.filter(request => request.name === 'graded/syntax').at(-1);
  assert.notEqual(next, first);
  await h.stop();
});

test('the checking mark pulses only for a reader who has not asked for reduced motion', () => {
  // SVG's own animation ignores the preference; a CSS animation can be stopped by it.
  const icon = fs.readFileSync(path.resolve(__dirname, '../media/gutter/checking.svg'), 'utf8');
  assert.doesNotMatch(icon, /<animate/);
  assert.match(icon, /rect \{ animation: pulse /);
  assert.match(icon, /@media \(prefers-reduced-motion: reduce\) \{ rect \{ animation: none; \} \}/);
});

test('the views typeset terms in a bundled face, or the editor font when the setting asks', async () => {
  const css = fs.readFileSync(path.join(__dirname, '../media/common.css'), 'utf8');
  const shipped = require('../package.json').files.map(pattern => pattern.replace(/\*+$/, ''));
  const fonts = [...css.matchAll(/url\((fonts\/[^)]+)\)/g)].map(match => match[1]);
  assert.ok(fonts.length >= 3);
  for (const font of fonts) {
    assert.ok(fs.existsSync(path.join(__dirname, '../media', font)), font);
    assert.ok(shipped.some(prefix => `media/${font}`.startsWith(prefix)), `${font} is packaged`);
  }
  const settings = {};
  const h = harness(settings); await h.ready(); await h.tick();
  const goals = h.goals();
  assert.match(goals.html, /font-src https:\/\/webview;/);
  assert.equal(goals.messages.at(-1).termFont, 'mathematical');
  settings['views.termFont'] = 'editor';
  h.handlers.configuration({ affectsConfiguration: name => name === 'graded.views.termFont' });
  await h.tick();
  assert.equal(goals.messages.at(-1).termFont, 'editor');
  await h.stop();
});
