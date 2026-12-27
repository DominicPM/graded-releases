'use strict';

const path = require('node:path');
const vscode = require('vscode');
const languageClient = require('vscode-languageclient/node');
const view = require('./proof-view');
const launch = require('./server-launch');
const { Sessions } = require('./session');
const { protocolVersion, requests } = require('./server-protocol');
const { Progress } = require('./progress');
const { createTheoryTracking } = require('./theory-tracking');
const { createCheckingPersistence } = require('./checking-persistence');
const { GoalsView } = require('./views/goals');
const { registerTrace } = require('./views/trace');
const { LibraryView } = require('./views/library');
const { SymbolsView } = require('./views/symbols');
const { symbols: mathematicalSymbols } = require('./mathematical-symbols');
const { registerEditing } = require('./editing');
const { createDocumentation } = require('./documentation');
const { createNotation } = require('./notation');
const { createStatusBar, outsideWorkspace } = require('./status-bar');
const themeColours = require('./theme-colours');
const { messages, states } = require('./media/protocol');
const { createProofActions, entityKinds } = require('./proof-actions');
const { createProofReader } = require('./proof-reader');

/** Checking more theories than this, or stopping as many, is confirmed first, since checking them takes a long time and every core. */
const largeFolder = 500;

/** The settings a server reads when it starts. */
const serverSettings = ['graded.serverPath', 'graded.jobs', 'graded.memoryLimit', 'graded.artefacts', 'graded.artefactCache', 'graded.ocamlc', 'graded.mlSdk', 'graded.theoryRoot', 'graded.libraryPath'];

let stopAll = async () => {};

/**
 * One standard language client per workspace, and the views that present what
 * it reports: the proof state at the cursor, the library, the symbols, and
 * checking progress in the editor, explorer and status bar. Under test, it
 * returns what the tests observe: the proof state as text, which is also
 * what Copy puts on the clipboard, the displayed snapshot and the checking
 * model; other extensions are given nothing.
 */
function activate(context) {
  // A newer request of each kind cancels and supersedes an older one.
  const tools = { search: { sequence: 0 }, goals: {}, notation: {}, documentation: {} };
  /** A token for a new request of a kind, cancelling the previous one. */
  const freshToken = tool => {
    tool.cancellation?.cancel();
    tool.cancellation = new vscode.CancellationTokenSource();
    return tool.cancellation.token;
  };
  const output = vscode.window.createOutputChannel('Graded', { log: true });
  let lastEditor;
  let disposed = false;
  let revealed = false;
  // The open theories whose checking is paused, by URI.
  const paused = new Set();

  const isTheory = editor => editor?.document.languageId === 'graded'
    && !editor.document.isClosed && editor.document.uri.scheme === 'file';
  const editor = () => isTheory(vscode.window.activeTextEditor) ? vscode.window.activeTextEditor : lastEditor;
  const only = uri => other => other === uri;
  const inFolder = key => uri => {
    const folder = vscode.Uri.parse(key).fsPath;
    const relative = path.relative(folder, vscode.Uri.parse(uri).fsPath);
    return relative !== '..' && !relative.startsWith('..' + path.sep) && !path.isAbsolute(relative);
  };

  /** Every notification the extension raises carries the same prefix. */
  function notify(kind, message, ...items) {
    return vscode.window[`show${kind}Message`](`Graded: ${message}`, ...items);
  }

  /** Report a failed command or view action once, in one form. */
  function report(error) {
    const message = String(error?.message || error);
    output.error(message);
    Promise.resolve(notify('Error', message)).catch(() => {});
  }

  /** A command whose failures are reported rather than left to VS Code's generic wrapper. */
  function register(name, callback) {
    return vscode.commands.registerCommand(name, async (...args) => {
      try { return await callback(...args); } catch (error) { report(error); return undefined; }
    });
  }

  // Each workspace folder and its theory root, beneath which theories are marked.
  const progress = new Progress(vscode, context.extensionUri, () => tracking.layout());
  const tracking = createTheoryTracking(vscode, progress, output);
  const goals = new GoalsView(vscode, context.extensionUri, (kind, snapshot, message) => actions.forGoals(kind, snapshot, message), report);
  const library = new LibraryView(vscode, context.extensionUri, (kind, message) => actions.forLibrary(library, kind, message), report);
  const symbols = new SymbolsView(vscode, context.extensionUri, context.globalState, insertSymbol, openLocation,
    () => notation.request(), report);
  const views = [goals, library, symbols];
  for (const view of views) view.showOutput = () => output.show(true);

  // The folders that hold theories beneath a theory root, by path, which
  // the Explorer offers to check; found again once tracking settles.
  let foldersTimer;
  progress.foldersChanged = () => {
    clearTimeout(foldersTimer);
    foldersTimer = setTimeout(() => {
      const folders = progress.theoryFolders().map(uri => vscode.Uri.parse(uri).fsPath);
      Promise.resolve(vscode.commands.executeCommand('setContext', 'graded.theoryFolders', folders)).catch(() => {});
      Promise.resolve(vscode.commands.executeCommand('setContext', 'graded.hasTheories', folders.length > 0)).catch(() => {});
    }, 250);
  };

  /** Give the views the theme's colours and the face for terms, and show them again. */
  let themeForeground;
  function styleViews() {
    const colours = themeColours.load(vscode, line => output.warn(line));
    themeForeground = colours.foreground;
    const termFont = vscode.workspace.getConfiguration('graded').get('views.termFont', 'mathematical') === 'editor' ? 'editor' : 'mathematical';
    for (const each of views) { each.colours = colours; each.termFont = termFont; each.publish(); }
  }

  const documentation = createDocumentation(vscode, line => output.warn(line), () => themeForeground);

  const sessions = new Sessions(vscode, languageClient, output, notify, {
    middleware: {
      provideHover: async (document, position, token, next) => {
        const hover = await next(document, position, token);
        return hover && new vscode.Hover(await Promise.all(hover.contents.map(content => documentation.markdown(content, document, position))), hover.range);
      },
      resolveCompletionItem: async (item, token, next) => {
        const resolved = await next(item, token);
        const active = editor();
        if (resolved?.documentation && active) {
          resolved.documentation = await documentation.markdown(resolved.documentation, active.document, active.selection.active);
        }
        return resolved;
      }
    },
    // Checking reports its progress with the same state many times over; only a
    // new state of a document shown can change what the views have read.
    status: (message, before) => {
      // An unfinished document says whether it is paused; a finished one leaves that as it was asked.
      if (message.state === states.paused) paused.add(message.uri);
      else if (message.state === states.pending || message.state === states.checking) paused.delete(message.uri);
      progress.status(message); statusBar.update();
      const changed = before?.state !== message.state || before?.version !== message.version || before?.generation !== message.generation;
      if (changed && (editor()?.document.uri.toString() === message.uri || goals.pins.some(pin => pin.snapshot.uri === message.uri))) schedule();
    },
    progress: message => { progress.progress(message); statusBar.update(); },
    theories: message => progress.theories(message),
    checks: (key, count) => statusBar.checked(key, count),
    // A new generation outdates the proof states its folder's server gave,
    // not the checking progress each document's own notifications report. It
    // is announced for any edit in the folder, and the server tells only
    // waiting documents, so the state at the cursor is asked for again here.
    invalidated: key => {
      if (outdateProofs(inFolder(key))) schedule();
      statusBar.update();
    },
    // A server that is gone takes both.
    forgotten: (key, contains) => {
      const folder = inFolder(key);
      const affected = uri => contains(uri) || folder(uri);
      if (outdateProofs(affected)) reader.supersede();
      for (const uri of [...paused]) if (affected(uri)) paused.delete(uri);
      statusBar.forgetChecks(key);
      progress.forgetWhere(affected);
      statusBar.update();
    },
    started: (key, settings) => { persistence.started(key, settings); documentation.prepare(); },
    health: () => statusBar.update(),
    restarted: () => { notation.invalidate(); schedule(); },
    lost: (key, message) => {
      notation.invalidate();
      const active = editor();
      if (active && sessions.keyOf(active.document) === key) clearProof(message);
      statusBar.update();
    }
  }, { setTimeout, clearTimeout });

  /** Outdate what is shown from the documents [affected] selects, and say whether that includes the active one. */
  function outdateProofs(affected) {
    goals.invalidate(affected);
    const active = editor();
    if (!active || !affected(active.document.uri.toString())) return false;
    notation.invalidate();
    return true;
  }

  const statusBar = createStatusBar({ vscode, sessions, progress, editor, isTheory, paused: uri => paused.has(uri) });
  const notation = createNotation({ sessions, symbols, goals, editor, output, isDisposed: () => disposed, token: () => freshToken(tools.notation) });

  /** The editor group theories are edited in, so that views never open files in the panel. */
  const sourceColumn = () => lastEditor?.viewColumn;

  async function openLocation(location) {
    const range = location.range;
    await vscode.window.showTextDocument(vscode.Uri.parse(location.uri), { viewColumn: sourceColumn(), preview: false,
      selection: new vscode.Range(range.start.line, range.start.character, range.end.line, range.end.character) });
  }

  /**
   * Open a declaration by its canonical kind and name, resolved in
   * [document]; several candidates are listed as references at [position].
   */
  async function openEntity(document, position, kind, name) {
    const targets = await sessions.definition(document, kind, name);
    if (targets.length === 1) await vscode.window.showTextDocument(targets[0].uri, { selection: targets[0].range, viewColumn: sourceColumn(), preview: false });
    else if (targets.length) await vscode.commands.executeCommand('editor.action.showReferences', document.uri,
      new vscode.Position(position.line, position.character), targets);
    else notify('Information', 'No source location is available for this declaration.');
  }

  /**
   * Insert text at every cursor of the theory last edited, and show it; the
   * focus returns to it unless [stay] keeps it where it is.
   */
  async function insertText(value, stay = false) {
    const target = isTheory(lastEditor) ? lastEditor : undefined;
    if (!target) throw new Error('Open a Graded theory to insert into.');
    await target.edit(builder => { for (const selection of target.selections || [target.selection]) builder.replace(selection, value); });
    await vscode.window.showTextDocument(target.document, { viewColumn: target.viewColumn, preserveFocus: stay });
  }

  /**
   * Insert [symbol]; [stay] keeps the focus in the Symbols view, to insert
   * several from the keyboard. From the Command Palette, which gives no
   * symbol, the symbol is chosen by its name or an abbreviation.
   */
  async function insertSymbol(symbol, stay = false) {
    if (symbol === undefined) {
      const chosen = await vscode.window.showQuickPick(Object.values(mathematicalSymbols).map(entry => ({
        label: `${entry.symbol}  ${entry.name}`, description: entry.abbreviations.map(name => `\\${name}`).join(' '), symbol: entry.symbol })),
      { title: 'Insert Symbol', placeHolder: 'A symbol, by its name or an abbreviation', matchOnDescription: true });
      if (!chosen) return;
      symbol = chosen.symbol;
    }
    if (typeof symbol !== 'string' || !symbol || symbol.length > 16) return;
    await insertText(symbol, stay === true);
    await symbols.used(symbol);
  }

  const reader = createProofReader({ vscode, sessions, goals, library, notation, output, notify, tools, freshToken, editor,
    isDisposed: () => disposed, resumeSearch: snapshot => actions.resumeSearch(snapshot), timers: { setTimeout, clearTimeout } });
  const { schedule, refresh, clearProof, refreshPins, comparePrevious } = reader;
  const actions = createProofActions({ vscode, sessions, goals, documentation, output, tools, freshToken,
    isDisposed: () => disposed, editor, isTheory, lastEditor: () => lastEditor, sourceColumn, insertText, openEntity,
    refreshPins, comparePrevious, follow, schedule });

  /** Stop the servers of the folders [keys], to start again as their theories are next shown. */
  async function restart(keys) {
    notation.invalidate();
    clearProof('Restarting the Graded server.');
    await Promise.all(keys.map(key => sessions.stop(key)));
    statusBar.update();
    if (disposed) return;
    // Start each folder's server again for its open theories, whether or
    // not one of them is the active editor's.
    for (const key of keys) {
      const document = vscode.workspace.textDocuments.find(document => isTheory({ document }) && sessions.keyOf(document) === key);
      if (document) sessions.clientFor(document);
    }
    select(editor());
  }

  /**
   * A server reads its settings when it starts, so when one changes for a
   * folder whose server has started, or could not with the old value, offer
   * to start it again.
   */
  function offerRestart(event) {
    const keys = (vscode.workspace.workspaceFolders || []).filter(folder => (sessions.started(folder.uri.toString()) || sessions.failure(folder.uri.toString()))
      && serverSettings.some(setting => event.affectsConfiguration(setting, folder.uri))).map(folder => folder.uri.toString());
    if (!keys.length) return;
    Promise.resolve(notify('Information', 'The Graded server settings changed. Restart the server to use them.', 'Restart Server'))
      .then(choice => { if (choice === 'Restart Server' && !disposed) return restart(keys.filter(key => sessions.started(key) || sessions.failure(key))); })
      .catch(error => output.error(String(error)));
  }

  function setFollowing(following) {
    Promise.resolve(vscode.commands.executeCommand('setContext', 'graded.following', following)).catch(() => {});
  }

  /** Follow the cursor or stop, as the Goals view and the menus show; whether that changed anything. */
  function follow(following) {
    const changed = goals.setFollow(following);
    if (changed) setFollowing(following);
    return changed;
  }

  function select(active) {
    if (isTheory(active)) {
      if (!vscode.workspace.getWorkspaceFolder(active.document.uri)) {
        lastEditor = undefined;
        clearProof(outsideWorkspace(vscode));
        statusBar.update();
        return;
      }
      const changedDocument = lastEditor?.document !== active.document;
      lastEditor = active;
      if (changedDocument && !revealed && !goals.view && vscode.workspace.getConfiguration('graded', active.document.uri).get('revealGoals', true)) {
        revealed = true;
        goals.reveal().catch(error => output.error(String(error)));
      }
      sessions.clientFor(active.document);
      schedule();
      progress.render(active.document.uri.toString());
    }
    statusBar.update();
  }

  /**
   * Ask the servers to check every theory beneath some folders, the ones
   * selected in the Explorer or chosen, without opening them: each server
   * checks them while none of its open documents waits, and the explorer and
   * the gutter show what they find.
   */
  async function checkFolder(target, selection) {
    let folders = Array.isArray(selection) && selection.length ? selection : target?.toString ? [target] : undefined;
    if (!folders) {
      folders = await vscode.window.showOpenDialog({ canSelectFiles: false, canSelectFolders: true, canSelectMany: true,
        openLabel: 'Check Theories', defaultUri: tracking.layout()[0] && vscode.Uri.parse(tracking.layout()[0].root) });
      if (!folders?.length) return;
    }
    // Selected folders can nest, and a theory is asked for once.
    const theories = [...new Map(folders.flatMap(folder => progress.theoriesIn(folder.toString())).map(theory => [theory.uri, theory])).values()];
    const named = folder => vscode.workspace.asRelativePath(folder, false);
    const place = folders.length === 1 ? named(folders[0]) : `the ${folders.length} folders chosen`;
    if (!theories.length) { notify('Information', `${folders.length === 1 ? `${place} holds` : `${place} hold`} no theories beneath the theory root.`); return; }
    if (theories.length > largeFolder) {
      const choice = await vscode.window.showWarningMessage(
        `Graded: ${place} holds ${theories.length} theories. Checking them all can take a long time and keep every processor core busy. Check them?`,
        { modal: true }, 'Check Theories');
      if (choice !== 'Check Theories') return;
    }
    const refused = await sessions.checkTheories(theories);
    if (refused.length) {
      output.warn(`Some theories in ${place} could not be checked:\n${refused.join('\n')}`);
      notify('Warning', `${refused.length} of the ${theories.length} theories in ${place} could not be checked; the Graded output channel says why.`);
    }
  }

  /** Withdraw the closed theories still to be checked, asking first when they are many, since a queue cannot be put back. */
  async function stopCheckingTheories() {
    const remaining = statusBar.remaining();
    if (remaining > largeFolder) {
      const choice = await vscode.window.showWarningMessage(
        `Graded: ${remaining} theories are still to be checked. Stop checking them? What has been checked is kept.`, { modal: true }, 'Stop Checking');
      if (choice !== 'Stop Checking') return;
    }
    await sessions.cancelChecks(statusBar.checking());
  }

  context.subscriptions.push(output, statusBar, progress,
    ...registerTrace(vscode),
    ...registerEditing(vscode),
    vscode.window.registerWebviewViewProvider('graded.goals', goals),
    vscode.window.registerWebviewViewProvider('graded.library', library),
    vscode.window.registerWebviewViewProvider('graded.symbols', symbols),
    vscode.window.registerFileDecorationProvider(progress),
    register('graded.showGoals', async () => { await goals.reveal(); await refresh(); }),
    // A notification about one folder's server names that folder; the
    // command palette names none, and restarts the active theory's.
    register('graded.restartServer', async folder => {
      if (disposed) return;
      if (typeof folder === 'string') {
        await restart([folder]);
        return;
      }
      const active = editor();
      const key = active && sessions.keyOf(active.document);
      if (!key) {
        notify('Information', active ? outsideWorkspace(vscode)
          : 'Open a Graded theory to restart the server that checks it.');
        return;
      }
      await restart([key]);
    }),
    register('graded.followCursor', () => { if (follow(true)) schedule(); }),
    register('graded.stopFollowingCursor', () => follow(false)),
    register('graded.freezeProofState', () => goals.pin(false)),
    register('graded.pinProofLocation', () => goals.pin(true)),
    register('graded.copyProofState', () => actions.forGoals('copy')),
    register('graded.goToProofSource', () => actions.forGoals(messages.source)),
    register('graded.chooseProofStep', () => actions.forGoals(messages.steps)),
    register('graded.insertSymbol', insertSymbol),
    register('graded.clearSearch', () => { tools.search.waiting = undefined; library.clearResults(); }),
    register('graded.refreshNotation', () => notation.request()),
    register('graded.checkFolder', checkFolder),
    register('graded.stopCheckingTheories', stopCheckingTheories),
    vscode.window.onDidChangeActiveTextEditor(select),
    // Moving the cursor in the editor already shown asks only for the proof state there.
    vscode.window.onDidChangeTextEditorSelection(event => {
      if (event.textEditor === lastEditor && isTheory(event.textEditor)) schedule();
      else if (isTheory(event.textEditor)) select(event.textEditor);
    }),
    vscode.window.onDidChangeVisibleTextEditors(() => progress.render()),
    vscode.window.onDidChangeActiveColorTheme(styleViews),
    vscode.workspace.onDidChangeConfiguration(event => {
      if (event.affectsConfiguration('graded.views.termFont') || themeColours.settings.some(setting => event.affectsConfiguration(setting))) styleViews();
      if (event.affectsConfiguration('graded.theoryRoot')) tracking.track();
      if (event.affectsConfiguration('graded.trace.server')) sessions.retrace().catch(error => output.warn(String(error)));
      offerRestart(event);
    }),
    vscode.workspace.onDidChangeTextDocument(event => {
      // Saving, or a change of dirty state, changes no text and no version.
      if (event.document.languageId !== 'graded' || !event.contentChanges.length) return;
      const uri = event.document.uri.toString();
      sessions.forgetDocument(uri);
      progress.edited(event);
      goals.relocatePins(uri, event.contentChanges);
      goals.invalidate(only(uri), true);
      statusBar.update();
      schedule();
    }),
    vscode.workspace.onDidCloseTextDocument(document => {
      const uri = document.uri.toString();
      sessions.forgetDocument(uri);
      progress.closed(uri);
      paused.delete(uri);
      reader.closed(uri);
      goals.invalidate(only(uri));
      if (lastEditor?.document === document) {
        lastEditor = undefined;
        clearProof('The theory was closed. Open a Graded theory to inspect its proof state.');
      }
      statusBar.update();
    }),
    vscode.workspace.onDidChangeWorkspaceFolders(event => {
      for (const folder of event.removed) {
        sessions.remove(folder, inFolder(folder.uri.toString()));
      }
      const active = editor();
      if (active && !vscode.workspace.getWorkspaceFolder(active.document.uri)) {
        lastEditor = undefined;
        clearProof(outsideWorkspace(vscode));
      }
      tracking.track();
      select(vscode.window.activeTextEditor);
      // A folder added or removed inside another changes which theories that one's server owns.
      sessions.regroup().then(() => { if (!disposed) select(vscode.window.activeTextEditor); })
        .catch(error => output.error(String(error)));
    }));

  stopAll = async () => {
    const saved = persistence.close();
    disposed = true;
    reader.stop();
    for (const tool of Object.values(tools)) tool.cancellation?.cancel();
    documentation.dispose();
    await Promise.all([saved, sessions.stopAll()]);
  };
  for (const [name, actionName, purpose] of [['pauseChecking', 'pause', 'pause its checking'],
    ['resumeChecking', 'resume', 'resume its checking'], ['recheck', 'recheck', 'check it again']]) {
    context.subscriptions.push(register(`graded.${name}`, async () => {
      const active = editor();
      if (!active) { notify('Information', `Open a Graded theory to ${purpose}.`); return; }
      const session = await sessions.require(active.document);
      const uri = active.document.uri.toString();
      await session.client.sendRequest(requests.checking, { textDocument: { uri }, action: actionName });
      if (actionName === 'pause') paused.add(uri); else paused.delete(uri);
      statusBar.update();
      goals.invalidate(only(uri)); schedule();
    }));
  }
  // A reference in documentation opens the declaration it names. Its
  // arguments arrive in a URI, so each is checked before it is used.
  context.subscriptions.push(register('graded.openEntity', async argument => {
    const { uri, position, kind, name } = argument || {};
    if (typeof uri !== 'string' || !entityKinds.has(kind) || typeof name !== 'string' || !name || name.length > 1024
        || !Number.isSafeInteger(position?.line) || !Number.isSafeInteger(position?.character)) return;
    const document = vscode.workspace.textDocuments.find(open => open.uri.toString() === uri && open.languageId === 'graded');
    if (document) await openEntity(document, position, kind, name);
  }));
  for (const [name, delta] of [['previousProofState', -1], ['nextProofState', 1]]) {
    context.subscriptions.push(register(`graded.${name}`, () =>
      actions.forGoals(messages.observation, goals.current, { id: (goals.current?.observation ?? 0) + delta })));
  }
  context.subscriptions.push(register('graded.searchTheorems', async () => {
    const active = editor();
    const word = active && active.document.getWordRangeAtPosition(active.selection.active, /[\p{L}\p{N}_.']+/u);
    await library.reveal(false);
    library.prefill(word ? active.document.getText(word) : '');
  }), register('graded.setupDiagnostics', () => {
    const active = editor();
    const owner = active && vscode.workspace.getWorkspaceFolder(active.document.uri);
    const folders = owner ? [owner] : vscode.workspace.workspaceFolders ?? [];
    if (!folders.length) output.info('Open a folder containing your Graded theories.');
    for (const folder of folders) {
      const key = folder.uri.toString();
      launch.setupDiagnostics(vscode, folder, sessions.describe(key), protocolVersion, sessions.runtime(key))
        .forEach(line => output.info(line));
    }
    output.show();
  }));
  const persistence = createCheckingPersistence({ vscode, context, output, model: progress.model, inFolder, timers: { setTimeout, clearTimeout } });
  const restored = persistence.restore();
  tracking.track();
  context.subscriptions.push(persistence);
  for (const document of vscode.workspace.textDocuments) progress.opened(document);
  context.subscriptions.push(vscode.workspace.onDidOpenTextDocument(document => progress.opened(document)));
  context.subscriptions.push(tracking);
  setFollowing(true);
  styleViews();
  select(vscode.window.activeTextEditor);
  if (context.extensionMode !== vscode.ExtensionMode.Test) return undefined;
  return { proofState: () => goals.message ?? view.render(goals.current ?? { state: states.pending, goals: [] }), snapshot: () => goals.current, checking: () => progress.model, restored };
}

async function deactivate() { await stopAll(); }

module.exports = { activate, deactivate };
