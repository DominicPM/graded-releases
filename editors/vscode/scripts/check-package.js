'use strict';
// Check what the package holds, as packaging lists it: every file the
// manifest names and nothing that is only for development, a README whose
// links work away from the repository, and bundles that load and typeset
// with only the packaged files, as an installed extension must.
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');
const { listFiles } = require('@vscode/vsce');

const root = path.resolve(__dirname, '..');
const manifest = require('../package.json');

/** The files the manifest names, such as the grammar, icons and walkthrough pages. */
function named(value) {
  if (typeof value === 'string') return /^[\w./-]+\.(?:js|json|png|svg|md|css)$/.test(value) ? [path.normalize(value)] : [];
  if (Array.isArray(value)) return value.flatMap(named);
  if (value && typeof value === 'object') return Object.values(value).flatMap(named);
  return [];
}

/** Why the packaged files are wrong, if they are. */
function problems(files) {
  const shipped = new Set(files);
  const missing = named([manifest.main, manifest.icon, manifest.contributes]).filter(file => !shipped.has(file))
    .map(file => `the manifest names ${file}, which is not packaged`);
  const extra = files.filter(file => /^(?:node_modules|scripts|test)\//.test(file) || file.endsWith('.map')
    || (file.endsWith('.js') && !/^(?:dist|media)\//.test(file)))
    .map(file => `${file} is for development only, but is packaged`);
  const readme = fs.readFileSync(path.join(root, 'README.md'), 'utf8');
  const relative = [...readme.matchAll(/\]\((?!https:|#)([^)]*)\)/g)]
    .map(([, link]) => `the README links to ${link}, which is relative to the repository`);
  return [...missing, ...extra, ...relative];
}

/**
 * Load the main bundle with a stand-in for VS Code, check that it leaves
 * MathJax unloaded, then typeset with the MathJax bundle, directly and on a
 * thread; run with only the
 * packaged files, so that a module left out of a bundle cannot be found.
 */
const probe = `
const Module = require('node:module');
const anything = new Proxy(function () {}, { get: (target, key) => key === 'prototype' ? {} : anything,
  apply: () => anything, construct: () => ({}) });
const load = Module._load;
Module._load = function (request, ...rest) { return request === 'vscode' ? anything : load.call(this, request, ...rest); };
const extension = require('./dist/extension.js');
if (typeof extension.activate !== 'function') throw new Error('the bundle exports no activate function');
if (Object.keys(require.cache).some(file => file.endsWith('maths-worker.js'))) throw new Error('MathJax loads with the extension');
const drawing = require('./dist/maths-worker.js').typeset(String.raw\`\\mathbb{R} \\to \\mathcal{C}\`, false);
if (!drawing.startsWith('<svg ') || drawing.includes('data-mjx-error')) throw new Error('MathJax cannot typeset: ' + drawing);
// The extension typesets on a thread started from the same bundle, as it finds it beside its own.
const worker = new (require('node:worker_threads').Worker)(require('node:path').resolve('dist/maths-worker.js'));
worker.once('error', error => { console.error(String(error)); process.exit(1); });
worker.once('message', ({ uri }) => {
  worker.terminate();
  if (typeof uri !== 'string' || !uri.startsWith('data:image/svg+xml')) { console.error('the typesetting thread answered ' + uri); process.exit(1); }
});
worker.postMessage({ id: 1, tex: 'x^2', display: false, colour: '#000000', exPixels: 7 });
`;

async function main() {
  const files = (await listFiles({ cwd: root })).map(path.normalize).sort();
  const found = problems(files);
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-package-'));
  try {
    for (const file of files) {
      fs.mkdirSync(path.dirname(path.join(directory, file)), { recursive: true });
      fs.copyFileSync(path.join(root, file), path.join(directory, file));
    }
    const run = spawnSync(process.execPath, ['-e', probe], { cwd: directory, encoding: 'utf8',
      env: { ...process.env, NODE_PATH: '' } });
    if (run.status !== 0 || run.stderr !== '') found.push(`the packaged bundles do not load on their own:\n${run.stderr}`);
  } finally {
    fs.rmSync(directory, { recursive: true, force: true });
  }
  if (found.length > 0) {
    for (const problem of found) console.error(problem);
    process.exit(1);
  }
  console.log(`${files.length} packaged files checked`);
}

main().catch(error => {
  console.error(error);
  process.exit(1);
});
