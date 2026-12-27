'use strict';

/**
 * The thread the extension typesets mathematics on. MathJax and its fonts are
 * most of the extension's code, so loading them is kept off the extension host,
 * which every extension shares: the host starts this file in a worker, sends
 * it {id, tex, display, colour, exPixels} and receives {id, uri} (see
 * maths.js) in reply. Required from the main thread instead, it is the
 * typesetter itself.
 */
const { isMainThread, parentPort } = require('node:worker_threads');
const maths = require('./maths');

if (!isMainThread && parentPort) {
  // A thread that cannot load MathJax ends with an error naming what is
  // missing, which the extension reports, rather than answering every
  // formula as if its TeX were invalid.
  maths.load();
  const port = parentPort;
  port.on('message', ({ id, tex, display, colour, exPixels }) => {
    let uri = null;
    try { uri = maths.render(tex, display, colour, exPixels); } catch (_) { uri = null; }
    port.postMessage({ id, uri });
  });
}

module.exports = maths;
