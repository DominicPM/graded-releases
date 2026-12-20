'use strict';

// What the generated-site suites share. They run from the source tree or from
// dune's build directory, so the editor's npm project is found from the source
// root. Loading this file gives the process its own temporary directory, which
// a passing run under dune removes; a run by hand keeps it for its screenshots.
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

const here = path.resolve(__dirname, '../..');
const sourceRoot = path.basename(path.dirname(here)) === '_build' ? path.resolve(here, '../..') : here;
const nodeModules = path.join(sourceRoot, 'editors/vscode/node_modules');
const gradedCli = path.join(sourceRoot, '_build/default/bin/graded_cli.exe');

const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'graded-site-test-'));
process.env.TMPDIR = scratch;
process.env.NODE_PATH = nodeModules;
process.on('exit', code => {
  if ((code === 0 && process.env.INSIDE_DUNE) || fs.readdirSync(scratch).length === 0)
    fs.rmSync(scratch, { recursive: true, force: true });
});

const temporaryDirectory = prefix => fs.mkdtempSync(path.join(scratch, prefix));

const missing = (what, remedy) => {
  process.stderr.write(`${what} is missing: ${remedy}\n`);
  process.exit(1);
};

const installDependencies = 'run npm --prefix editors/vscode ci';
const installBrowser = 'run editors/vscode/node_modules/.bin/playwright install chromium';

const requireMathJax = () => {
  if (!fs.existsSync(path.join(nodeModules, '@mathjax/src'))) missing('MathJax', installDependencies);
};

const onPath = program => (process.env.PATH || '').split(path.delimiter).some(directory => fs.existsSync(path.join(directory, program)));

const requireTikz = () => {
  for (const program of ['pdflatex', 'kpsewhich', 'pdftocairo'])
    if (!onPath(program)) missing(program, 'install TeX and Poppler, as docs/installation.md describes');
};

const launchBrowser = async () => {
  if (!fs.existsSync(path.join(nodeModules, 'playwright'))) missing('Playwright', installDependencies);
  const { chromium } = require(path.join(nodeModules, 'playwright'));
  if (!fs.existsSync(chromium.executablePath())) missing('Playwright\'s Chromium', installBrowser);
  return chromium.launch({ headless: true });
};

module.exports = { gradedCli, launchBrowser, requireMathJax, requireTikz, temporaryDirectory };
