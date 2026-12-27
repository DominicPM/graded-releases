'use strict';

/**
 * The status bar: what the active theory's server is doing, and how far the
 * closed theories asked for have been checked.
 */

const { states } = require('./media/protocol');

/** Commands the status bar's tooltip offers. */
const statusCommands = [['graded.pauseChecking', 'Pause'], ['graded.resumeChecking', 'Resume'], ['graded.recheck', 'Recheck'],
  ['graded.restartServer', 'Restart server'], ['graded.setupDiagnostics', 'Setup diagnostics']];

/**
 * [text], a status-bar text, as a screen reader should say it: without
 * icons, with the checked state that only an icon shows said in words.
 */
function spoken(text) {
  return text.replace(/^\$\(check\) Graded$/, 'Graded: checked')
    .replace(/^(\$\(sync~spin\) Graded): (\d+)\/(\d+)$/, '$1: $2 of $3 commands checked')
    .replace(/\$\([^)]*\)\s*/g, '');
}

/**
 * Why a saved theory outside every folder of the workspace is not checked,
 * and what would have it checked: a server checks the theories of one
 * workspace folder.
 */
function outsideWorkspace(vscode) {
  return vscode.workspace.workspaceFolders?.length
    ? 'This theory is outside the workspace\'s folders, so no server checks it. Add its folder to the workspace to check it and inspect its proof state.'
    : 'No folder is open, so no server checks this theory. Open the folder that holds it to check it and inspect its proof state.';
}

function createStatusBar({ vscode, sessions, progress, editor, isTheory, paused }) {
  const status = vscode.window.createStatusBarItem('graded.status', vscode.StatusBarAlignment.Left, 10);
  status.name = 'Graded';
  // How far each folder's server has checked the closed theories asked for,
  // by folder, while some are still to be checked.
  const checks = new Map();
  const checksStatus = vscode.window.createStatusBarItem('graded.checks', vscode.StatusBarAlignment.Left, 9);
  checksStatus.name = 'Graded theory checks';
  let checking;
  function showChecks() {
    let done = 0, total = 0;
    for (const count of checks.values()) if (count.done < count.total) { done += count.done; total += count.total; }
    if (total) {
      checksStatus.text = `$(sync~spin) Graded: theories ${done} of ${total}`;
      checksStatus.tooltip = `Checked ${done} of the ${total} theories asked for. Click to stop checking the rest.`;
      checksStatus.command = 'graded.stopCheckingTheories';
      checksStatus.accessibilityInformation = { label: spoken(checksStatus.text) };
      checksStatus.show();
    } else checksStatus.hide();
    if (Boolean(total) === checking) return;
    checking = Boolean(total);
    Promise.resolve(vscode.commands.executeCommand('setContext', 'graded.checkingTheories', checking)).catch(() => {});
  }

  function update() {
    setWorking();
    setPaused();
    // An untitled theory has no theory name until it is saved, so no server checks it.
    if (vscode.window.activeTextEditor?.document.languageId === 'graded' && vscode.window.activeTextEditor.document.uri.scheme === 'untitled') {
      status.backgroundColor = undefined;
      status.text = '$(info) Graded: unsaved';
      status.tooltip = 'Graded checks theories saved in a workspace folder. Save this one as a .grd file beneath the theory root, '
        + 'where its path names it: Demo/Example.grd is the theory Demo.Example.';
      status.command = 'workbench.action.files.save';
      status.accessibilityInformation = { label: spoken(status.text) };
      status.show();
      return;
    }
    // Nor has a saved theory outside every workspace folder.
    const shown = vscode.window.activeTextEditor;
    if (isTheory(shown) && !vscode.workspace.getWorkspaceFolder(shown.document.uri)) {
      const folders = Boolean(vscode.workspace.workspaceFolders?.length);
      status.backgroundColor = undefined;
      status.text = folders ? '$(info) Graded: outside the workspace' : '$(info) Graded: no folder open';
      status.tooltip = outsideWorkspace(vscode);
      status.command = folders ? 'workbench.action.addRootFolder' : 'vscode.openFolder';
      status.accessibilityInformation = { label: spoken(status.text) };
      status.show();
      return;
    }
    const active = editor();
    if (!active || !sessions.keyOf(active.document)
        || (vscode.window.activeTextEditor && !isTheory(vscode.window.activeTextEditor))) { status.hide(); return; }
    const key = sessions.keyOf(active.document);
    const failure = sessions.failure(key);
    if (failure) {
      status.text = `$(error) Graded: ${failure.status}`;
      status.tooltip = failure.message;
      // A server that is gone is red, and clicking the item does what the failure asks for.
      status.backgroundColor = new vscode.ThemeColor('statusBarItem.errorBackground');
      status.command = 'graded.restartServer';
      status.accessibilityInformation = { label: spoken(status.text) };
      status.show();
      return;
    }
    if (sessions.unresponsive(key)) {
      status.text = '$(warning) Graded: server not responding';
      status.tooltip = 'The Graded server has not answered a request in time. It may be busy with a large check. Click to restart it.';
      status.backgroundColor = new vscode.ThemeColor('statusBarItem.warningBackground');
      status.command = 'graded.restartServer';
      status.accessibilityInformation = { label: spoken(status.text) };
      status.show();
      return;
    }
    const state = sessions.state(active.document);
    const rebuilt = sessions.rebuiltBuild(key) !== undefined;
    // A server whose executable was rebuilt still checks, so its progress stays and the item turns yellow.
    status.backgroundColor = rebuilt ? new vscode.ThemeColor('statusBarItem.warningBackground') : undefined;
    // A theory paused once checked keeps its verdict, so the pause that holds its next edit is shown beside it.
    const held = state !== states.paused && paused(active.document.uri.toString());
    const summary = progress.summary(active.document, state);
    status.text = summary + (held ? ' $(debug-pause)' : '') + (rebuilt ? ' $(warning) rebuilt' : '');
    // Why the theory was never checked, or which imports are loading, comes first, as text.
    const reason = progress.reason(active.document);
    const loading = progress.importsDetail(active.document, state);
    const tooltip = new vscode.MarkdownString();
    if (rebuilt) tooltip.appendText('The server executable was rebuilt since this server started. Restart the server to check with the new build.\n\n');
    if (held) tooltip.appendText('Checking is paused: edits to this theory wait until you resume it.\n\n');
    if (reason) tooltip.appendText(`${reason.message}\n\n`);
    if (loading) tooltip.appendText(`${loading}\n\n`);
    tooltip.appendMarkdown(`Show Goals\n\n${statusCommands.map(([command, label]) =>
      `[${label}](command:${command})`).join(' · ')}`);
    tooltip.isTrusted = { enabledCommands: statusCommands.map(([command]) => command) };
    status.tooltip = tooltip;
    status.command = 'graded.showGoals';
    status.accessibilityInformation = { label: spoken(summary) + (held ? '; checking is paused' : '') + (rebuilt ? '; the server was rebuilt, restart it to use the new build' : '') };
    status.show();
  }

  /** Offer the proof, checking and server commands while a Graded theory is being worked on. */
  let working;
  function setWorking() {
    const now = Boolean(editor());
    if (now === working) return;
    working = now;
    Promise.resolve(vscode.commands.executeCommand('setContext', 'graded.theory', now)).catch(() => {});
  }

  /** Tell the keys and menus which of Pause and Resume the active theory's checking would take. */
  let shownPaused;
  function setPaused() {
    const active = editor();
    const now = Boolean(active) && paused(active.document.uri.toString());
    if (now === shownPaused) return;
    shownPaused = now;
    Promise.resolve(vscode.commands.executeCommand('setContext', 'graded.checkingPaused', now)).catch(() => {});
  }

  return {
    update,
    /** How far a folder's server has checked the closed theories asked for. */
    checked(key, count) { checks.set(key, count); showChecks(); },
    forgetChecks(key) { checks.delete(key); showChecks(); },
    /** The folders still checking theories asked for. */
    checking: () => [...checks].filter(([, count]) => count.done < count.total).map(([key]) => key),
    /** How many of the theories asked for are still to be checked. */
    remaining: () => [...checks.values()].reduce((sum, { done, total }) => sum + total - done, 0),
    dispose() { status.dispose(); checksStatus.dispose(); }
  };
}

module.exports = { createStatusBar, outsideWorkspace };
