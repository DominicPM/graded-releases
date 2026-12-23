// @ts-check
'use strict';

/**
 * What the Goals and Library views, and the commands beside them, ask of a
 * displayed proof state: one table of actions for each view, by the kind of
 * message that asks for it. An action that sends the server anything is
 * first validated against the current document, session and generation; one
 * asked of a state the checker has moved on from reads the state again
 * instead. A search reports to the view that asked for it; everything else
 * reports to the Goals view.
 */
const { messages, states } = require('./media/protocol');
const { validReply, sameSnapshot, cite } = require('./proof-model');
const { errorCodes } = require('./session');
const { requests } = require('./server-protocol');
const view = require('./proof-view');

/** The declaration kinds the server documents; see docs/editor-protocol.md. */
const entityKinds = new Set(['theory', 'constant', 'type', 'class', 'fact', 'notation', 'bundle', 'locale',
  'interpretation', 'module', 'method']);

/**
 * An action on a snapshot: the displayed state or a pin's, what the page's
 * message said, and the view to report to.
 * @typedef {(snapshot: any, message: any, target: any) => Promise<void> | void} Action
 */

/**
 * The actions, given what they act through: [goals], the Goals view;
 * [tools], each kind of request's latest cancellation, with the search
 * waiting for a settled state; [freshToken(tool)], a token for a new request
 * of a kind, cancelling the previous one; [lastEditor()], the theory last
 * edited; [follow(following)] and [schedule()], to follow the cursor and
 * read its state again; and [refreshPins] and [comparePrevious], as the
 * proof state's reader does.
 */
function createProofActions({ vscode, sessions, goals, documentation, output, tools, freshToken, isDisposed, editor,
  isTheory, lastEditor, sourceColumn, insertText, openEntity, refreshPins, comparePrevious, follow, schedule }) {
  /**
   * An action asked of a state the checker has moved on from, which is
   * ordinary while a theory is edited and so is no error: the state is read
   * again, and a search runs by itself once it has been. What Goals shows
   * stands still while it is not following the cursor, so only then, or with
   * no theory open, does anything need doing by hand.
   */
  function outOfDate(kind, message, target) {
    const say = text => target.showResult({ message: text });
    if (!goals.follow) { say('This proof state is out of date. Follow the cursor to bring it up to date.'); return; }
    if (!editor()) { say('Open a Graded theory to bring the proof state up to date.'); return; }
    if (kind === messages.search) { tools.search.waiting = { message, target }; say('Waiting for an up-to-date proof state…'); }
    else say('This proof state was out of date and is being read again. Try again in a moment.');
    schedule();
  }

  /** Whether [reply] still answers a question asked of [snapshot], the state still shown. */
  function answers(snapshot, reply, session, document) {
    return session.isCurrent() && document.version === snapshot.version && reply.generation === snapshot.generation
      && reply.generation >= sessions.generation(session.key) && sameSnapshot(snapshot, goals.current);
  }

  /** The open document [snapshot] was read from, if it is still open. */
  const documentOf = snapshot => vscode.workspace.textDocuments.find(doc => doc.uri.toString() === snapshot.uri && !doc.isClosed);

  /**
   * The document, session and request parameters of [snapshot], if it is
   * still current; otherwise the action of [kind] is out of date.
   */
  async function current(kind, snapshot, message, target) {
    const document = documentOf(snapshot);
    if (!document || snapshot.stale || document.version !== snapshot.version) { outOfDate(kind, message, target); return undefined; }
    const session = await sessions.require(document);
    if (session.id !== snapshot.session || snapshot.generation < sessions.generation(session.key)) { outOfDate(kind, message, target); return undefined; }
    const params = { textDocument: { uri: snapshot.uri, version: snapshot.version },
      generation: snapshot.generation, position: snapshot.position, observation: snapshot.observation };
    if (params.observation === undefined) delete params.observation;
    return { document, session, params };
  }

  /**
   * [run], for a snapshot there is: an action with nothing shown does nothing.
   * @param {Action} run
   * @returns {Action}
   */
  const shown = run => async (snapshot, message, target) => { if (snapshot) await run(snapshot, message, target); };

  /** Show the place [at] in [snapshot]'s document. */
  async function showPlace(snapshot, at) {
    if (!Number.isSafeInteger(at?.line) || !Number.isSafeInteger(at?.character) || at.line < 0 || at.character < 0) return;
    const document = await vscode.workspace.openTextDocument(vscode.Uri.parse(snapshot.uri));
    await vscode.window.showTextDocument(document, { selection: new vscode.Range(at.line, at.character, at.line, at.character),
      preview: false, viewColumn: sourceColumn() });
  }

  /** Open the declaration a message names, or answer its tooltip's request for documentation. */
  async function entity(kind, snapshot, message, target) {
    const document = documentOf(snapshot);
    if (!document || !entityKinds.has(message.kind) || typeof message.name !== 'string' || !message.name || message.name.length > 1024) return;
    if (kind === messages.entity) { await openEntity(document, snapshot.position, message.kind, message.name); return; }
    if (!Number.isSafeInteger(message.id)) return;
    // A tooltip shows the name without its documentation; hovering is no reason to interrupt.
    let content;
    try {
      const session = await sessions.require(document);
      // Each view's tooltip supersedes only that view's previous one.
      content = await session.client.sendRequest(requests.documentation, {
        textDocument: { uri: snapshot.uri }, kind: message.kind, name: message.name },
      freshToken(tools.documentation[target.id] ??= {}));
    } catch (error) {
      // A tooltip superseded by the next one hovered is no failure.
      if (error?.code !== errorCodes.requestCancelled) output.warn(`Documentation: ${error.message || error}`);
      return;
    }
    target.documentation(message.id, typeof content?.value === 'string'
      ? await documentation.html(content.value, message.kind, message.name, content.codeSpans) : undefined);
  }

  /** Show the observation [message.id] of the proof [snapshot] shows, and stop following the cursor. */
  async function observation(snapshot, message, target) {
    const settled = await current(messages.observation, snapshot, message, target);
    if (!settled) return;
    const { document, session, params } = settled;
    if (!Number.isSafeInteger(message.id) || !snapshot.observations?.some(item => item.id === message.id)) return;
    let reply;
    try {
      reply = await session.client.sendRequest(requests.goals, { ...params, observation: message.id });
    } catch (error) {
      if (error?.code !== errorCodes.contentModified) throw error;
      outOfDate(messages.observation, message, target);
      return;
    }
    if (answers(snapshot, reply, session, document) && validReply(reply)) {
      follow(false);
      const shownState = { ...reply, session: session.id, position: snapshot.position };
      goals.update(shownState, true);
      await comparePrevious(session, shownState);
    }
  }

  /** Search the facts visible at [snapshot] for [message.query], reporting to [target]. */
  async function search(snapshot, message, target) {
    tools.search.waiting = undefined;
    const settled = await current(messages.search, snapshot, message, target);
    if (!settled) return;
    const { document, session, params } = settled;
    const value = message.query;
    if (typeof value !== 'string' || value.length > 4096) return;
    const tool = tools.search;
    const actionId = ++tool.sequence;
    const token = freshToken(tool);
    const pending = { message: 'Searching…' };
    target.showResult(pending);
    // A reply that no longer applies is searched for again, unless a newer
    // request or proof state has already replaced its placeholder.
    const outdated = () => {
      if (!isDisposed() && actionId === tool.sequence && target.result === pending) outOfDate(messages.search, message, target);
    };
    let reply;
    try {
      reply = await session.client.sendRequest(requests.search,
        { ...params, query: value, pattern: typeof message.pattern === 'string' ? message.pattern.slice(0, 4096) : '',
          compatibleOnly: message.compatibleOnly === true },
        token);
    } catch (error) {
      if (isDisposed() || actionId !== tool.sequence) return;
      if (error?.code === errorCodes.contentModified || !sameSnapshot(snapshot, goals.current)) { outdated(); return; }
      throw error;
    }
    if (isDisposed() || actionId !== tool.sequence) return;
    if (!answers(snapshot, reply, session, document)) { outdated(); return; }
    if (reply.items !== undefined && !Array.isArray(reply.items)) throw new Error('The server sent malformed search results.');
    target.showResult({ ...reply, at: cite(snapshot.uri, snapshot.position) });
  }

  /** @type {Record<string, Action>} The names shared by both views. */
  const naming = {
    [messages.insertName]: shown(async (_, message) => {
      if (typeof message.name === 'string' && message.name.length <= 1024) await insertText(message.name);
    }),
    [messages.entity]: shown((snapshot, message, target) => entity(messages.entity, snapshot, message, target)),
    [messages.documentation]: shown((snapshot, message, target) => entity(messages.documentation, snapshot, message, target))
  };

  /** @type {Record<string, Action>} What the Goals view and the proof-state commands ask. */
  const goalsActions = {
    ...naming,
    [messages.follow]: () => { follow(true); schedule(); },
    [messages.stopFollowing]: () => { follow(false); },
    [messages.retry]: () => { schedule(); },
    copy: shown(async snapshot => { await vscode.env.clipboard.writeText(view.render(snapshot)); }),
    // The snapshot's own place, or a place in its document that the view names, such as a failure's.
    [messages.source]: shown(snapshot => showPlace(snapshot, snapshot.position)),
    [messages.location]: shown((snapshot, message) => showPlace(snapshot, message)),
    [messages.returnFocus]: shown(async () => {
      const target = lastEditor();
      if (isTheory(target)) await vscode.window.showTextDocument(target.document, { viewColumn: target.viewColumn, preserveFocus: false });
    }),
    [messages.step]: shown(async (snapshot, message, target) => {
      if (message.delta === -1 || message.delta === 1) await observation(snapshot, { id: (snapshot.observation ?? 0) + message.delta }, target);
    }),
    [messages.steps]: shown(async (snapshot, _, target) => {
      const picked = await vscode.window.showQuickPick((snapshot.observations || []).map(each => ({
        label: `${each.id + 1}. ${each.phase}`, description: cite(snapshot.uri, each.range.start),
        detail: `${each.goalCount} ${each.goalCount === 1 ? 'goal' : 'goals'}`, id: each.id })),
      { placeHolder: 'Proof step to show' });
      if (picked) await observation(snapshot, { id: picked.id }, target);
    }),
    [messages.observation]: shown(observation),
    [messages.recheckPin]: shown(async snapshot => {
      const document = documentOf(snapshot);
      if (!document) throw new Error(`Open ${cite(snapshot.uri, snapshot.position)} to check this pin again.`);
      const session = await sessions.clientFor(document);
      if (session) await refreshPins(session, true);
    })
  };

  /** @type {Record<string, Action>} What the Library view asks. */
  const libraryActions = { ...naming, [messages.search]: shown(search) };

  /**
   * The action of [kind] in [table]; a kind it lacks is a defect of the view that asked.
   * @param {Record<string, Action>} table
   * @param {string} kind
   * @returns {Action}
   */
  const lookup = (table, kind) => {
    const run = table[kind];
    if (!run) throw new Error(`No proof action is called ${JSON.stringify(kind)}.`);
    return run;
  };

  return {
    goals: goalsActions,
    library: libraryActions,
    /** Act for the Goals view, on [snapshot], by default the state it shows. */
    forGoals: (kind, snapshot = goals.current, message = {}) => lookup(goalsActions, kind)(snapshot, message, goals),
    /** Act for [library], on the state the Goals view shows. */
    forLibrary: (library, kind, message = {}) => lookup(libraryActions, kind)(goals.current, message, library),
    /** Run the search that was waiting for a settled state, now that [snapshot] is one. */
    resumeSearch(snapshot) {
      const { waiting } = tools.search;
      if (!waiting || snapshot.state === states.pending || snapshot.state === states.checking) return;
      tools.search.waiting = undefined;
      Promise.resolve(search(snapshot, waiting.message, waiting.target)).catch(error => waiting.target.failed(error));
    }
  };
}

module.exports = { createProofActions, entityKinds };
