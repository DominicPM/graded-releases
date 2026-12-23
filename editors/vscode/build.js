'use strict';

/**
 * Bundles the extension for its package, which ships without `node_modules`.
 * MathJax and its fonts are most of the code, so they form a second bundle,
 * `dist/maths-worker.js`, which the extension runs on a thread of its own
 * when it first typesets a formula, so that loading it never blocks the
 * extension host.
 */

const path = require('node:path');
const esbuild = require('esbuild');

/** Writes the minified bundles `extension.js` and `maths-worker.js`, without source maps, to `directory`. */
function build(directory = path.join(__dirname, 'dist')) {
  esbuild.buildSync({
    entryPoints: [path.join(__dirname, 'extension.js'), path.join(__dirname, 'maths-worker.js')],
    outdir: directory, bundle: true, minify: true, platform: 'node', target: 'node20',
    external: ['vscode'], logLevel: 'warning'
  });
}

if (require.main === module) build();

module.exports = { build };
