// @ts-check
'use strict';

/**
 * Reading the proof state at the cursor for the Goals view: once the cursor
 * or the checker has settled, the state there, the observation before it
 * for comparison, and the tracked pins again. Each new reading supersedes
 * the one before, so a reply to a superseded reading is never shown.
 */
const view = require('./proof-view');
const { validReply, cite } = require('./proof-model');
const { states, verdicts } = require('./media/protocol');
const { requests } = require('./server-protocol');

/** How long a server may leave a proof state unanswered before the Goals view says so, in milliseconds. */
const slowReply = 20000;

/** How long the cursor and the checker must settle before their state is read, in milliseconds. */
const settling = 100;

/**
 * The reader for [goals] and [library], which reads through [sessions] at
 * the cursor of [editor()], refreshes [notation] afterwards, cancels a
 * superseded reading's request through [freshToken(tools.goals)], and runs
 * a search waiting for a settled state with [resumeSearch]. [timers] are the
 * extension's own.
 */
function createProofReader({ vscode, sessions, goals, library, notation, output, notify, tools, freshToken, editor,
  isDisposed, resumeSearch, timers }) {
  /** The latest reading, which supersedes every earlier one. */
  let sequence = 0;
  let timer;
  /** What each tracked pin was last read for, once the server had settled it. */
  const pinsSettled = new WeakMap();
  /** The files whose names the server cannot use, each explained once. */
  const unnamed = new Set();

  /** Read the state at the cursor once the cursor and the checker settle. */
  function schedule() {
    ++sequence;
    timers.clearTimeout(timer);
    if (!isDisposed()) timer = timers.setTimeout(() => { refresh().catch(error => output.error(String(error))); }, settling);
  }

  /** Abandon any reading in progress, and show [message] in place of a proof state. */
  function clearProof(message) {
    stop();
    goals.clear(message);
  }

  /** Abandon any reading in progress, and any about to begin. */
  function stop() {
    ++sequence;
    timers.clearTimeout(timer);
  }

  /** Abandon any reading in progress; one about to begin still does. */
  function supersede() { ++sequence; }

  async function refresh() {
    const active = editor();
    if (!active || isDisposed()) return;
    const expected = { uri: active.document.uri.toString(), version: active.document.version, sequence: ++sequence };
    const position = active.selection.active;
    const session = await sessions.clientFor(active.document);
    if (!session && !isDisposed() && sequence === expected.sequence) {
      const message = sessions.failure(sessions.keyOf(active.document))?.message;
      if (message) clearProof(message);
    }
    if (!session || isDisposed() || sequence !== expected.sequence) return;
    const silent = timers.setTimeout(() => {
      if (!isDisposed() && sequence === expected.sequence) goals.requestFailed(`The server has not answered for ${slowReply / 1000} seconds. It may be busy; the state appears when it does.`);
    }, slowReply);
    try {
      const at = { line: position.line, character: position.character };
      const token = freshToken(tools.goals);
      const reply = await session.client.sendRequest(requests.goals, { textDocument: { uri: expected.uri }, position: at }, token);
      if (isDisposed() || active.document.version !== expected.version || !view.isCurrent(reply, expected, sequence)) return;
      if (Number.isSafeInteger(reply.generation) && reply.generation < sessions.generation(session.key)) return;
      if (reply.state === states.failed && reply.diagnostic?.code === 'workspace.name') explainName(expected.uri, reply.diagnostic.message);
      if (!validReply(reply)) {
        output.error('Proof state: the server sent a malformed reply.');
        goals.requestFailed('The server sent a proof state this view cannot read.');
        return;
      }
      const snapshot = { ...reply, session: session.id, position: at };
      goals.update(snapshot);
      if (goals.current === snapshot) {
        library.context(cite(snapshot.uri, at));
        resumeSearch(snapshot);
        await comparePrevious(session, snapshot, token);
      }
      await refreshPins(session, false, token);
      notation.refresh();
    } catch (error) {
      if (!isDisposed() && sequence === expected.sequence) {
        output.warn(`Proof state: ${error.message || error}`);
        goals.requestFailed(`The proof state could not be read: ${error.message || error}`);
      }
    } finally { timers.clearTimeout(silent); }
  }

  /** The observation before the displayed one, whose goals the view compares with its own. */
  async function comparePrevious(session, snapshot, token) {
    if (!Number.isSafeInteger(snapshot.observation) || snapshot.observation < 1) return;
    // The comparison only embellishes the state shown, so failing to read it is no failure of the state.
    let previous;
    try {
      previous = await session.client.sendRequest(requests.goals, { textDocument: { uri: snapshot.uri },
        position: snapshot.position, observation: snapshot.observation - 1, generation: snapshot.generation, background: true }, token);
    } catch (error) { output.debug(`Previous proof state: ${error.message || error}`); return; }
    if (goals.current === snapshot && validReply(previous) && previous.version === snapshot.version) goals.compareWith(previous);
  }

  /** A file the server cannot name is never checked, so say why once per file. */
  function explainName(uri, message) {
    if (unnamed.has(uri)) return;
    unnamed.add(uri);
    Promise.resolve(notify('Warning', `This file cannot be checked. ${message}`, 'Show Setup Diagnostics'))
      .then(choice => { if (choice === 'Show Setup Diagnostics') return vscode.commands.executeCommand('graded.setupDiagnostics'); })
      .catch(error => output.error(String(error)));
  }

  /**
   * Read the tracked pins in [session]'s folder again. A pin already read
   * for its document's version in this generation has nothing new to say
   * unless the user [insists], so moving the cursor costs no requests.
   */
  async function refreshPins(session, insists = false, token = undefined) {
    const generation = sessions.generation(session.key);
    for (const pin of goals.pins) {
      if (!pin.tracked || sessions.keyOf({ uri: vscode.Uri.parse(pin.snapshot.uri) }) !== session.key) continue;
      const document = vscode.workspace.textDocuments.find(doc => doc.uri.toString() === pin.snapshot.uri && !doc.isClosed);
      if (!document) continue;
      const version = document.version;
      const settled = pinsSettled.get(pin);
      if (!insists && settled?.version === version && settled.generation === generation && settled.session === session.id) continue;
      const previous = pin.snapshot;
      try {
        const reply = await session.client.sendRequest(requests.goals, {
          textDocument: { uri: pin.snapshot.uri }, position: pin.anchor, background: true
        }, token);
        if (isDisposed() || !session.isCurrent() || document.version !== version || !validReply(reply)
            || reply.generation < sessions.generation(session.key)) continue;
        const stale = !verdicts.includes(reply.state);
        if (stale) pinsSettled.delete(pin);
        else pinsSettled.set(pin, { version, generation, session: session.id });
        goals.updatePin(pin.id, { ...reply, session: session.id, position: pin.anchor }, stale);
      } catch (_) {
        if (pin.snapshot === previous) goals.updatePin(pin.id, previous, true);
      }
    }
  }

  return {
    schedule, refresh, clearProof, stop, supersede, comparePrevious, refreshPins,
    /** [uri] was closed: if it is opened again and still cannot be named, say why again. */
    closed: uri => { unnamed.delete(uri); }
  };
}

module.exports = { createProofReader };
