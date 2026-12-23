'use strict';

/**
 * Keeping checking states between windows, with the checker that decided them.
 */
const fs = require('node:fs');
const launch = require('./server-launch');
const { CheckingStore } = require('./checking-store');

/** How long checking must be quiet before its states are saved, and the longest unsaved changes are left, in milliseconds. */
const saving = Object.freeze({ quiet: 10000, longest: 60000 });

/** How many files are examined at once when the saved states are checked against the files. */
const concurrency = 64;

/**
 * [timers] are the setTimeout and clearTimeout to use, and [now] the clock in
 * milliseconds. A state is saved once checking has been quiet for a while,
 * not while every report and keystroke changes them; but during a long check
 * that never goes quiet it is saved at least every [saving.longest], so that
 * a window the host kills loses at most that much progress. [close] saves
 * what is left when the window closes.
 */
function createCheckingPersistence({ vscode, context, output, model, inFolder, timers, now = Date.now }) {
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
  // [stat] is what is known of the file, as {mtimeMs, size}, when it has already been read.
  function stamp(uri, stat) {
    const target = vscode.Uri.parse(uri);
    if (target.scheme !== 'file') return undefined;
    const checker = checkers.get(vscode.workspace.getWorkspaceFolder(target)?.uri.toString());
    if (checker === undefined) return undefined;
    if (vscode.workspace.textDocuments.some(document => document.uri.toString() === uri && document.isDirty)) return undefined;
    try {
      const { mtimeMs, size } = stat ?? fs.statSync(target.fsPath);
      return { checker, file: `${mtimeMs}:${size}` };
    } catch (_) { return undefined; }
  }
  /** Stat the files of [uris], a few at a time, so that the host stays responsive however many there are. */
  async function stats(uris) {
    const found = new Map();
    const queue = [...uris];
    const next = async () => {
      for (let uri = queue.pop(); uri !== undefined; uri = queue.pop()) {
        const target = vscode.Uri.parse(uri);
        if (target.scheme !== 'file') continue;
        try { found.set(uri, await fs.promises.stat(target.fsPath)); } catch (_) { /* a missing file has no stamp */ }
      }
    };
    await Promise.all(Array.from({ length: Math.min(concurrency, queue.length) }, next));
    return found;
  }
  /** The first change not yet saved, if any. */
  let dirtySince;
  /** The states of the last window being taken up, which nothing is saved before, lest they be overwritten by less. */
  let restoring = Promise.resolve();
  function save() {
    timers.clearTimeout(saveTimer); saveTimer = undefined;
    dirtySince = undefined;
    return store ? restoring.then(() => store.save(model.save(stamp))) : Promise.resolve();
  }
  let closed = false;
  const subscription = model.onDidChange(() => {
    if (closed) return;
    timers.clearTimeout(saveTimer);
    dirtySince ??= now();
    saveTimer = timers.setTimeout(save, Math.max(0, Math.min(saving.quiet, dirtySince + saving.longest - now())));
  });

  return {
    started,
    /** Take up the states of the last window, whose files are examined without blocking the host. */
    restore() {
      restoring = (async () => {
        const saved = await store?.load();
        if (!saved) return;
        const files = await stats(Object.keys(saved.theories));
        model.restore(saved, uri => stamp(uri, files.get(uri)));
      })().catch(error => output.warn(`Checking states: ${error.message || error}`));
      return restoring;
    },
    close() { const saved = save(); closed = true; return saved; },
    dispose() { subscription.dispose(); }
  };
}

module.exports = { createCheckingPersistence };
