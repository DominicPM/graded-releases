/* What the extension and its pages agree about a proof state. It is loaded
   by both: as a module in the extension, and as a script in a page, where it
   is window.gradedProofState and follows protocol.js. */
// @ts-check
'use strict';
(function (exports, { verdicts }) {
  /** Whether a state settled and current enough to act on. */
  exports.available = reply => !!reply && !reply.stale && verdicts.includes(reply.state);

  /** Percent-decoded text; text that is not valid encoding is shown as it is. */
  exports.decoded = text => { try { return decodeURIComponent(text); } catch (_) { return text; } };

  /** Locations are cited to people as File.grd:line:column, one-based, as the server cites them in its messages. */
  exports.cite = (uri, position) => `${exports.decoded(String(uri).split('/').at(-1))}:${(position?.line ?? 0) + 1}:${(position?.character ?? 0) + 1}`;
})(typeof module === 'object' ? module.exports : (/** @type {any} */ (window).gradedProofState = {}),
  typeof module === 'object' ? require('./protocol') : /** @type {any} */ (window).gradedProtocol);
