'use strict';

/**
 * Bundles the extension for its package, which ships without `node_modules`.
 * MathJax and its fonts are most of the code, so they form a second bundle,
 * `dist/maths.js`, which the extension requires when it first typesets a
 * formula rather than when it starts.
 */

const path = require('node:path');
const esbuild = require('esbuild');

/** Writes the minified bundles `extension.js` and `maths.js`, without source maps, to `directory`. */
function build(directory = path.join(__dirname, 'dist')) {
  esbuild.buildSync({
    entryPoints: [path.join(__dirname, 'extension.js'), path.join(__dirname, 'maths.js')],
    outdir: directory, bundle: true, minify: true, platform: 'node', target: 'node20',
    external: ['vscode', './maths'], logLevel: 'warning'
  });
}

if (require.main === module) build();

module.exports = { build };
