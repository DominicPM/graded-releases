/* The names the extension shares with its servers and its pages: the
   checking states a server reports, with the two the extension adds, and the
   kinds of message a view and its page exchange. It is loaded by both: as a
   module in the extension, and as a script in a page, where it is
   window.gradedProtocol. Each table is frozen, so that a name is compared
   with its entry rather than with a string literal that could drift. */
// @ts-check
'use strict';
(function (exports) {
  /**
   * The checking states. A server reports a document's, in [graded/status]
   * and [graded/goals], and a command's, in [graded/progress], as pending,
   * checking, checked, failed or paused; and a theory's, in
   * [graded/theories], as pending, checking, checked, failed, outdated or
   * unchecked. The extension adds [stopped], for what a server left
   * unsettled when it went away, and [blocked], for a command after a failed
   * one, which never ran.
   * @enum {string}
   */
  const states = Object.freeze({
    pending: 'pending', checking: 'checking', checked: 'checked', failed: 'failed', paused: 'paused',
    outdated: 'outdated', unchecked: 'unchecked', stopped: 'stopped', blocked: 'blocked'
  });
  exports.states = states;

  /** The states a document can be in, as a server reports it. */
  exports.documentStates = Object.freeze([states.pending, states.checking, states.checked, states.failed, states.paused]);

  /** The states that are a verdict on a text, which an outdated theory keeps. */
  exports.verdicts = Object.freeze([states.checked, states.failed]);

  /**
   * The kinds of message a page and its view exchange, each a message's
   * [type]. Every page sends [ready] once it has loaded and [showOutput] to
   * open the output channel, and receives [state], the whole presentation.
   * A page showing terms sends [entity] to open a declaration, [insertName]
   * to insert a name, and [documentation] with an id for a tooltip's
   * documentation, which the view answers with a [documentation] message
   * carrying that id. Goals' pages also act on the proof state and its pins,
   * naming the revision they rendered; Library's send [search]; Symbols' send
   * [insert], [open] and [notation], and receive the [palette] once.
   * @enum {string}
   */
  exports.messages = Object.freeze({
    ready: 'ready', showOutput: 'showOutput', state: 'state', documentation: 'documentation',
    entity: 'entity', insertName: 'insertName',
    source: 'source', location: 'location', observation: 'observation', step: 'step', steps: 'steps',
    follow: 'follow', stopFollowing: 'stopFollowing', returnFocus: 'returnFocus', retry: 'retry',
    pin: 'pin', unpin: 'unpin', pinSource: 'pinSource', recheckPin: 'recheckPin', compare: 'compare', dismiss: 'dismiss',
    search: 'search',
    insert: 'insert', open: 'open', notation: 'notation', palette: 'palette'
  });
})(typeof module === 'object' ? module.exports : (/** @type {any} */ (window).gradedProtocol = {}));
