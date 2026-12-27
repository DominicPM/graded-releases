// @ts-check
'use strict';

/**
 * What the extension and the Graded server say to each other beyond standard
 * LSP: the proof protocol's version, the names of its notifications and
 * requests, the shapes of their payloads, and the checks that make a payload
 * from outside safe to use. docs/editor-protocol.md is the reference for the
 * meaning of each; a test keeps its tables and this file's names, and the
 * server's, the same. Everything that speaks to the server takes its names
 * from here, so that no method name or version is written twice.
 */

/** The proof protocol version this extension speaks; see docs/editor-protocol.md. */
const protocolVersion = 13;

/** The notifications the server sends, by the name this extension uses. */
const notifications = Object.freeze({
  status: 'graded/status', progress: 'graded/progress', checks: 'graded/checks', theories: 'graded/theories'
});

/** The requests the extension sends the server, by the name this extension uses. */
const requests = Object.freeze({
  goals: 'graded/goals', search: 'graded/search', definition: 'graded/definition', documentation: 'graded/documentation',
  syntax: 'graded/syntax', checking: 'graded/checking', check: 'graded/check', checkCancel: 'graded/checkCancel',
  ping: 'graded/ping'
});

/** The request the extension sends, and nothing else, to tell that a server still answers: one the protocol loop answers at once, asking no work of it. */
const heartbeatRequest = requests.ping;

/** @typedef {{line: number, character: number}} Position A zero-based line and UTF-16 code unit column. */
/** @typedef {{start: Position, end: Position}} Range */
/** @typedef {{text: string, spans: Span[]}} Term A displayed term or type; each span's offsets are UTF-16 code units of `text`. */
/** @typedef {{start: number, end: number, token: string, entity?: {kind: string, name: string}, type?: string, expansion?: string}} Span */

/**
 * @typedef {object} StatusNotification `graded/status`: a document's checking state.
 * @property {string} uri
 * @property {number} version
 * @property {number} generation
 * @property {string} state One of the document states of media/protocol.js.
 * @property {{kind: string, message: string}} [reason]
 * @property {string} [queuedBehind]
 * @property {{read: number, found: number, latest?: string}} [discovery]
 * @property {{checked: number, total: number, current?: string[], more?: number}} [imports]
 */

/**
 * @typedef {object} ProgressNotification `graded/progress`: the states of a document's commands.
 * @property {string} uri
 * @property {number} version
 * @property {number} generation
 * @property {{range: Range, state: string}[]} commands
 */

/**
 * @typedef {object} TheoryReport One theory of a `graded/theories` notification.
 * @property {string} uri
 * @property {string} state
 * @property {string} [verdict]
 * @property {string} [changed]
 * @property {string[]} [imports]
 */

/**
 * @typedef {object} TheoriesNotification `graded/theories`: the theories whose state changed.
 * @property {number} generation
 * @property {TheoryReport[]} theories
 */

/** @typedef {{done: number, total: number}} ChecksNotification `graded/checks`: how far the closed-theory queue has come. */

/** @typedef {{names: string[]}} CheckRequest `graded/check`: closed theories to check, by name. */
/** @typedef {{refused?: {name: string, message: string}[]}} CheckReply */

/** Whether a value from a server is a count: a nonnegative integer. */
function isCount(value) {
  return Number.isSafeInteger(value) && /** @type {number} */ (value) >= 0;
}

/**
 * The `graded/checks` payload if it is one, as {done, total}, and otherwise undefined.
 * @param {any} message
 * @returns {ChecksNotification | undefined}
 */
function readChecks(message) {
  return isCount(message?.done) && isCount(message?.total) ? { done: message.done, total: message.total } : undefined;
}

/**
 * The reports of a `graded/theories` payload that have the fields the extension reads: a string `uri` and `state`.
 * @param {any} message
 * @returns {TheoryReport[] | undefined} undefined if the payload has no `theories` array
 */
function readTheories(message) {
  if (!Array.isArray(message?.theories)) return undefined;
  return message.theories.filter(/** @param {any} theory */ theory => typeof theory?.uri === 'string' && typeof theory.state === 'string');
}

module.exports = { protocolVersion, notifications, requests, heartbeatRequest, isCount, readChecks, readTheories };
