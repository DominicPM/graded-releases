'use strict';

/**
 * Finding and watching the theory files of every workspace folder.
 */
const launch = require('./server-launch');

function createTheoryTracking(vscode, progress, output) {
  let layout = [];
  // Theory files are found and watched beneath each folder's theory root
  // only, as the files.exclude setting allows, and found again when a root
  // or the workspace's folders change. A directory created, deleted or moved
  // is reported once, so its theories are found or forgotten together.
  let theoryWatchers = [];
  function findTheories(base) {
    Promise.resolve(vscode.workspace.findFiles(new vscode.RelativePattern(base, '**/*.grd')))
      .then(found => progress.track((found || []).map(uri => uri.toString())))
      .catch(error => output.warn(`Theory files: ${error.message || error}`));
  }
  function track() {
    layout = (vscode.workspace.workspaceFolders || []).map(folder => ({ folder: folder.uri.toString(),
      root: vscode.Uri.file(launch.folderSettings(vscode, folder).root).toString() }));
    progress.retrack();
    for (const watcher of theoryWatchers) watcher.dispose();
    theoryWatchers = [];
    for (const { root } of layout) {
      const base = vscode.Uri.parse(root);
      findTheories(base);
      const watcher = vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(base, '**/*.grd'));
      const directories = vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(base, '**'), false, true, false);
      theoryWatchers.push(watcher, directories,
        watcher.onDidCreate(uri => progress.track([uri.toString()])),
        watcher.onDidDelete(uri => { progress.model.fileChanged(uri.toString()); progress.track([uri.toString()], false); }),
        watcher.onDidChange(uri => progress.model.fileChanged(uri.toString())),
        directories.onDidCreate(uri => { if (progress.holdsTheories(uri.toString())) findTheories(uri); }),
        directories.onDidDelete(uri => progress.removed(uri.toString())));
    }
  }

  return { track, layout: () => layout, dispose() { for (const watcher of theoryWatchers) watcher.dispose(); } };
}

module.exports = { createTheoryTracking };
