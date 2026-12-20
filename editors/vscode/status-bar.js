'use strict';

/**
 * The status bar: what the active theory's server is doing, and how far the
 * closed theories asked for have been checked.
 */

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

function createStatusBar({ vscode, sessions, progress, editor, isTheory }) {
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
    // An untitled theory has no theory name until it is saved, so no server checks it.
    if (vscode.window.activeTextEditor?.document.languageId === 'graded' && vscode.window.activeTextEditor.document.uri.scheme === 'untitled') {
      status.text = '$(info) Graded: unsaved';
      status.tooltip = 'Graded checks theories saved in a workspace folder. Save this one as a .grd file beneath the theory root, '
        + 'where its path names it: Demo/Example.grd is the theory Demo.Example.';
      status.command = 'workbench.action.files.save';
      status.accessibilityInformation = { label: spoken(status.text) };
      status.show();
      return;
    }
    const active = editor();
    if (!active || !sessions.keyOf(active.document)
        || (vscode.window.activeTextEditor && !isTheory(vscode.window.activeTextEditor))) { status.hide(); return; }
    const failure = sessions.failure(sessions.keyOf(active.document));
    if (failure) {
      status.text = `$(warning) Graded: ${failure.status}`;
      status.tooltip = failure.message;
      // Clicking the item does what the failure asks for.
      status.command = 'graded.restartServer';
      status.accessibilityInformation = { label: spoken(status.text) };
      status.show();
      return;
    }
    const state = sessions.state(active.document);
    status.text = progress.summary(active.document, state);
    // Why the theory was never checked, or which imports are loading, comes first, as text.
    const reason = progress.reason(active.document);
    const loading = progress.importsDetail(active.document, state);
    const tooltip = new vscode.MarkdownString();
    if (reason) tooltip.appendText(`${reason.message}\n\n`);
    if (loading) tooltip.appendText(`${loading}\n\n`);
    tooltip.appendMarkdown(`Show Goals\n\n${statusCommands.map(([command, label]) =>
      `[${label}](command:${command})`).join(' · ')}`);
    tooltip.isTrusted = { enabledCommands: statusCommands.map(([command]) => command) };
    status.tooltip = tooltip;
    status.command = 'graded.showGoals';
    status.accessibilityInformation = { label: spoken(status.text) };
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

  return {
    update,
    /** How far a folder's server has checked the closed theories asked for. */
    checked(key, count) { checks.set(key, count); showChecks(); },
    forgetChecks(key) { checks.delete(key); showChecks(); },
    /** The folders still checking theories asked for. */
    checking: () => [...checks].filter(([, count]) => count.done < count.total).map(([key]) => key),
    dispose() { status.dispose(); checksStatus.dispose(); }
  };
}

module.exports = { createStatusBar };
