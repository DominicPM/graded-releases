'use strict';

// The markup `graded_cli html` writes, where figures_browser_test.cjs drives
// figures.js on a hand-written page.
const { gradedCli, launchBrowser, requireTikz, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const { execFileSync } = require('node:child_process');
const { pathToFileURL } = require('node:url');
requireTikz();
const repo = path.resolve(__dirname, '../..');
const root = temporaryDirectory('graded-generated-figures-');
const source = path.join(root, 'source'), output = path.join(root, 'site');
const diagrams = path.join(source, 'assets/diagrams/analysis');
fs.mkdirSync(diagrams, { recursive: true });
for (const file of ['wirtinger.js', 'wirtinger.svg'])
  fs.copyFileSync(path.join(repo, 'src/mathematics/assets/diagrams/analysis', file), path.join(diagrams, file));
const picture = (alternative, length) => `/// \`\`\`tikz ${alternative}
/// \\begin{tikzpicture}
///   \\draw[->] (0,0) -- node[above] {$x$} (${length},0);
/// \\end{tikzpicture}
/// \`\`\``;
// The same picture twice: each inlined copy must keep its glyphs to itself.
fs.writeFileSync(path.join(source, 'FigurePage.grd'), `/// A page of generated figures.
///
${picture('The first line, labelled x', 2)}
///
${picture('The second line, labelled x', 2)}
///
${picture('A line too long for a narrow page', 20)}
///
/// \`\`\`interactive Energy of a periodic function
/// assets/diagrams/analysis/wirtinger.js
/// \`\`\`
theory FigurePage where
`);
execFileSync(gradedCli,
  ['html', '--cold', '--root', source, '--output', output, 'FigurePage'], { stdio: 'pipe' });
const mime = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml', '.woff2': 'font/woff2' };
const server = http.createServer((request, response) => {
  const file = path.resolve(output, '.' + decodeURIComponent(new URL(request.url, 'http://localhost').pathname));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || !fs.statSync(file).isFile()) { response.writeHead(404).end(); return; }
  response.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream');
  response.end(fs.readFileSync(file));
});
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const url of [pathToFileURL(path.join(output, 'FigurePage.html')).href, `http://127.0.0.1:${server.address().port}/FigurePage.html`]) {
      const page = await browser.newPage({ viewport: { width: 1100, height: 900 } });
      const errors = [];
      page.on('pageerror', error => errors.push(error.message));
      page.on('requestfailed', request => errors.push(`failed to load ${request.url()}`));
      page.on('response', response => { if (response.status() >= 400) errors.push(`${response.status()} for ${response.url()}`); });
      await page.goto(url);

      const pictures = page.locator('.diagram-viewport svg.tikz');
      assert.equal(await pictures.count(), 3, 'each TikZ fence is drawn inline');
      assert.equal(await page.locator('pre.tikz').count(), 0, 'no picture is left undrawn');
      assert.deepEqual(await pictures.evaluateAll(svgs => svgs.map(svg => svg.getAttribute('aria-label'))),
        ['The first line, labelled x', 'The second line, labelled x', 'A line too long for a narrow page']);
      for (const index of [0, 1, 2]) {
        const box = await pictures.nth(index).boundingBox();
        assert.ok(box && box.width > 0 && box.height > 0, 'a drawn picture occupies the page');
      }

      const figure = page.locator('.interactive-figure[data-script="assets/diagrams/analysis/wirtinger.js"]');
      assert.equal(await figure.count(), 1);
      const preview = figure.locator('svg.figure-preview');
      assert.equal(await preview.getAttribute('aria-label'), 'Energy of a periodic function',
        'the fence supplies the figure its accessible name');
      const description = await preview.getAttribute('aria-describedby');
      await figure.scrollIntoViewIfNeeded();
      await page.waitForSelector('.interactive-figure.figure-ready');
      assert.equal(await page.locator('.figure-failed').count(), 0);
      assert.equal(await figure.locator('.figure-board').count(), 1, 'the generated script mounts its board');
      assert.equal(await figure.locator('.figure-board').getAttribute('aria-describedby'), description,
        'the mounted board keeps the description the generator inlined');
      assert.equal(await page.locator('script[src="assets/diagrams/analysis/wirtinger.js"]').count(), 1);

      assert.deepEqual(await page.evaluate(() => {
        const seen = new Set(), repeated = [];
        for (const { id } of document.querySelectorAll('[id]')) { if (seen.has(id)) repeated.push(id); seen.add(id); }
        return repeated;
      }), [], 'generated figures share a document without repeating an id');
      assert.deepEqual(await page.evaluate(() => [...document.querySelectorAll('svg use')]
        .map(use => use.getAttribute('href') || use.getAttribute('xlink:href'))
        .filter(target => !target.startsWith('#') || !document.getElementById(target.slice(1)))), [],
      'every glyph a picture uses resolves within the page');

      // A wide picture keeps readable labels and scrolls on a narrow page.
      await page.setViewportSize({ width: 375, height: 760 });
      const wide = page.locator('.diagram-viewport:has(svg.tikz.wide)');
      await page.waitForFunction(() => document.querySelector('.diagram-viewport:has(svg.tikz.wide)').tabIndex === 0);
      assert.equal(await wide.getAttribute('role'), 'region', 'an overflowing picture is announced as a region');
      const minimum = await wide.locator('svg').evaluate(svg => parseFloat(svg.style.minWidth));
      assert.ok(minimum > 375, 'the picture is wider than the page');
      assert.equal(await wide.locator('svg').evaluate(svg => svg.getBoundingClientRect().width), minimum,
        'the picture shrinks no further than its readable width');
      await wide.scrollIntoViewIfNeeded();
      await wide.focus();
      await page.keyboard.press('ArrowRight');
      await page.waitForFunction(() => document.querySelector('.diagram-viewport:has(svg.tikz.wide)').scrollLeft > 0);
      assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false, 'the page itself does not scroll sideways');
      assert.deepEqual(errors, []);
      await page.close();
      console.log('Generated figures passed at', url.startsWith('file:') ? 'file://' : 'HTTP');
    }
  } finally {
    await browser.close();
    server.close();
    fs.rmSync(root, { recursive: true, force: true });
  }
})().catch(error => { console.error(error); process.exit(1); });
