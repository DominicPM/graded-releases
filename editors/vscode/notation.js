'use strict';

/**
 * The notation in scope at the cursor, for the Symbols view, kept current as
 * the checker and the cursor move.
 */
const { cite } = require('./proof-model');
const { errorCodes } = require('./session');
const { requests } = require('./server-protocol');

function createNotation({ sessions, symbols, goals, editor, output, isDisposed, token }) {
  let notationAt;
  let notationPending;
  let notationEpoch = 0;
  let wantsNotation = false;

  /** Mark the listing stale, and forget any in-flight reply from an older checker. */
  function invalidate() {
    ++notationEpoch;
    notationAt = undefined;
    notationPending = undefined;
    symbols.staleScope();
  }

  /** The notation in scope at the full cursor position, in this checker generation. */
  async function refresh() {
    const active = editor();
    // Only once the Symbols view has asked for it: the listing can be long.
    if (!wantsNotation || !symbols.visible || isDisposed()) return;
    if (!active) { symbols.noScope('Open a Graded theory to see the notation in scope at the cursor.'); return; }
    const uri = active.document.uri.toString();
    const version = active.document.version;
    const positionAt = () => {
      const proof = goals.current;
      return proof?.uri === uri && proof.version === version && !proof.stale
        ? proof.proofRange?.start ?? active.selection.active : active.selection.active;
    };
    const position = { ...positionAt() };
    const epoch = notationEpoch;
    let pending;
    try {
      const session = await sessions.clientFor(active.document);
      if (epoch !== notationEpoch || isDisposed()) return;
      if (!session) { symbols.noScope(sessions.failure(sessions.keyOf(active.document))?.message ?? 'No Graded server is running for this theory.'); return; }
      const id = session.id;
      const generation = sessions.generation(session.key);
      const key = JSON.stringify([uri, version, position.line, position.character, id, generation, epoch]);
      if (key === notationAt || key === notationPending?.key) return;
      pending = { key };
      notationPending = pending;
      const entries = await session.client.sendRequest(requests.syntax, {
        textDocument: { uri }, position }, token());
      const now = positionAt();
      if (notationPending === pending && session.isCurrent() && session.id === id
          && epoch === notationEpoch && sessions.generation(session.key) === generation
          && editor()?.document === active.document && active.document.version === version
          && now.line === position.line && now.character === position.character && !isDisposed()) {
        if (!Array.isArray(entries)) throw new Error('the server’s reply was not a list of notation');
        notationAt = key;
        symbols.scope(cite(uri, position), entries);
      }
    } catch (error) {
      // A request that a newer one or a newer checker has taken over, and so
      // cancelled, failed for no reason worth reporting.
      const superseded = pending && (notationPending !== pending || epoch !== notationEpoch);
      if (superseded || error?.code === errorCodes.requestCancelled || isDisposed()) return;
      output.warn(`Notation: ${error.message || error}`);
      if (pending) symbols.scopeFailed(cite(uri, position), String(error.message || error));
    } finally {
      if (pending && notationPending === pending) notationPending = undefined;
    }
  }

  /** The view has asked: read the listing afresh, and keep it current from now on. */
  function request() {
    invalidate();
    wantsNotation = true;
    return refresh();
  }

  return { invalidate, refresh, request };
}

module.exports = { createNotation };
