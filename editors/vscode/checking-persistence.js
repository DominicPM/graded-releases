'use strict';

/**
 * Keeping checking states between windows, with the checker that decided them.
 */
const fs = require('node:fs');
const launch = require('./server-launch');
const { CheckingStore } = require('./checking-store');

/**
 * [timers] are the setTimeout and clearTimeout to use; a state is saved once
 * checking has been quiet for a while, and when [close] is called with the
 * window, not while every report and keystroke changes them.
 */
function createCheckingPersistence({ vscode, context, output, model, inFolder, timers }) {
  // Checking states outlive editors, windows and servers: every theory file
  // beneath a theory root is decorated, and what was known when the window
  // last closed stands for the files that have not changed since.
  const store = context.storageUri && new CheckingStore(context.storageUri.fsPath, line => output.warn(line));
  // Earlier versions kept the states in the workspace's memento, where they outweighed everything else.
  if (context.workspaceState.get('graded.checking') !== undefined) {
    Promise.resolve(context.workspaceState.update('graded.checking', undefined)).catch(error => output.warn(String(error)));
  }
  let saveTimer;
  // A state is the verdict of one checker: the server executable as built,
  // with the theory root, compiler and SDK it was started with. Each
  // folder's states belong to the checker that last started for it, and a
  // different one, as after a rebuild, discards them.
  const checkers = new Map();
  function checkerStamp(settings) {
    // A bare command name is stamped as the file PATH finds for it.
    const file = target => {
      if (!target) return '';
      const found = launch.executablePath(target) ?? target;
      try { const stat = fs.statSync(found); return `${found}@${stat.mtimeMs}:${stat.size}`; } catch (_) { return target; }
    };
    return JSON.stringify([file(settings.command), settings.root, file(settings.ocamlc), settings.sdk ?? '', settings.artefacts ?? 'off', settings.artefactCache ?? '']);
  }
  function started(key, settings) {
    const checker = checkerStamp(settings);
    if (checkers.has(key) && checkers.get(key) !== checker) model.discard(inFolder(key));
    checkers.set(key, checker);
  }
  for (const folder of vscode.workspace.workspaceFolders || []) {
    if (!checkers.has(folder.uri.toString())) checkers.set(folder.uri.toString(), checkerStamp(launch.folderSettings(vscode, folder)));
  }
  // A file's stamp names its checker, so that another checker's verdicts are never restored.
  function stamp(uri) {
    const target = vscode.Uri.parse(uri);
    if (target.scheme !== 'file') return undefined;
    const checker = checkers.get(vscode.workspace.getWorkspaceFolder(target)?.uri.toString());
    if (checker === undefined) return undefined;
    if (vscode.workspace.textDocuments.some(document => document.uri.toString() === uri && document.isDirty)) return undefined;
    try { const stat = fs.statSync(target.fsPath); return { checker, file: `${stat.mtimeMs}:${stat.size}` }; } catch (_) { return undefined; }
  }
  function save() {
    timers.clearTimeout(saveTimer); saveTimer = undefined;
    return store ? store.save(model.save(stamp)) : Promise.resolve();
  }
  let closed = false;
  const subscription = model.onDidChange(() => {
    timers.clearTimeout(saveTimer);
    if (!closed) saveTimer = timers.setTimeout(save, 10000);
  });

  return {
    started,
    restore() { model.restore(store?.load(), stamp); },
    close() { const saved = save(); closed = true; return saved; },
    dispose() { subscription.dispose(); }
  };
}

module.exports = { createCheckingPersistence };
