'use strict';
const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict'), fs = require('node:fs'), path = require('node:path'), http = require('node:http');
const repo = path.resolve(__dirname, '../..'), output = temporaryDirectory('graded-algebra-figure-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/algebra'), path.join(output, 'assets/diagrams/algebra'), { recursive: true });
const svg = fs.readFileSync(path.join(output, 'assets/diagrams/algebra/matrix-action.svg'), 'utf8').replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"></head><body><main><figure class="diagram"><div class="interactive-figure" data-script="assets/diagrams/algebra/matrix-action.js">${svg}<div class="figure-stage" hidden></div></div><figcaption>Matrix action and composition order</figcaption></figure></main><script src="assets/figures.js"></script></body></html>`);
const server = http.createServer((request, response) => {
  const file = path.join(output, decodeURIComponent(request.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { response.writeHead(404).end(); return; }
  response.setHeader('Content-Type', ({ '.js': 'text/javascript', '.css': 'text/css', '.html': 'text/html', '.svg': 'image/svg+xml' })[path.extname(file)] || 'application/octet-stream'); response.end(fs.readFileSync(file));
});
const multiply = (a, b) => a.map(row => b[0].map((_, column) => row.reduce((sum, value, index) => sum + value * b[index][column], 0)));
const pair = column => `(${column.map(row => (Math.abs(row[0]) < 1e-10 ? 0 : row[0]).toFixed(3)).join(', ')})`;
const range = (input, value) => input.evaluate((input, value) => { input.value = String(value); input.dispatchEvent(new Event('input', { bubbles: true })); }, value);
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1100, height: 1100 } }), errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/index.html`); await page.waitForSelector('.figure-ready');
      assert.deepEqual(await page.locator('.figure-stage').evaluate(stage => [...stage.children].map(node => node.className)),
        ['figure-board jxgbox', 'figure-controls', 'figure-explanation figure-readout', 'figure-explanation figure-readout', 'figure-explanation figure-readout', 'figure-explanation', 'figure-explanation', 'figure-explanation']);
      const status = page.locator('[role=status]'); assert.equal(await status.getAttribute('aria-live'), 'polite'); assert.equal(await status.getAttribute('aria-atomic'), 'true');
      const inputs = page.locator('.figure-slider input'), progress = page.locator('input[aria-label="Animation progress"]');
      for (const [x, y, s, a] of [[0, 1, 1, .5], [1.5, -1.5, 1.5, -1], [-1, .5, -1.5, .25], [.5, 1, 0, 0], [1, 0, 1, .5], [0, 0, 1, 0], [1, 1, 1, 1], [.5, -.5, -1, 0]]) {
        for (const [i, value] of [x, y, s, a].entries()) await range(inputs.nth(i), value);
        const A = [[1, 0], [0, a]], B = [[1, s], [0, 1]], v = [[x], [y]];
        const direct = multiply(multiply(A, B), v), sequential = multiply(A, multiply(B, v)), reversed = multiply(B, multiply(A, v));
        const identity = await page.locator('.figure-readout').nth(1).textContent();
        assert.ok(identity.includes(`Direct (AB)v = ${pair(direct)}`) && identity.includes(`sequential A(Bv) = ${pair(sequential)}`), identity);
        assert.ok((await page.locator('.figure-readout').nth(2).textContent()).includes(`Reverse order B(Av) = ${pair(reversed)}`));
        for (const t of [0, .25, .5, .75, 1]) {
          await range(progress, t);
          const expected = t <= .5 ? multiply([[1, 2 * t * s], [0, 1]], v) : multiply([[1, 0], [0, 1 + (2 * t - 1) * (a - 1)]], multiply(B, v));
          const actual = await page.evaluate(() => { const point = Object.values(JXG.boards)[0].select('P'); return [point.X(), point.Y()]; });
          assert.ok(actual.every((value, i) => Math.abs(value - expected[i][0]) < 1e-9), JSON.stringify({ actual, expected }));
        }
      }
      assert.match(await page.locator('.figure-readout').nth(2).textContent(), /kernel is nontrivial/);
      for (const [i, value] of [1, 0, 1, .5].entries()) await range(inputs.nth(i), value);
      assert.match(await page.locator('.figure-readout').nth(2).textContent(), /agree for this input, although the two matrices do not commute/);
      for (const [i, value] of [0, 1, 1, .5].entries()) await range(inputs.nth(i), value);
      await status.evaluate(node => { window.statusChanges = 0; new MutationObserver(records => window.statusChanges += records.length).observe(node, {childList:true}); });
      await range(progress, 0); await page.locator('.figure-playback button').first().click();
      await page.waitForFunction(() => Object.values(JXG.boards)[0].select('P').X() > .01);
      assert.ok(Number(await progress.inputValue()) > 0);
      assert.equal(await page.evaluate(() => window.statusChanges), 0, 'Stable outcome is not announced on every animation frame');
      const moving = await page.evaluate(() => Object.values(JXG.boards)[0].select('P').X()); assert.ok(moving > .01, 'Play visibly moves the recomputed vector endpoint');
      await page.locator('.figure-playback button').nth(1).click(); assert.match(await page.locator('.figure-readout').nth(1).textContent(), /Moving P = \(0\.000, 1\.000\)/);
      await page.emulateMedia({ reducedMotion: 'reduce' }); await page.waitForFunction(() => document.querySelector('.figure-playback button').textContent === 'Step');
      await page.locator('.figure-playback button').first().click(); const stopped = await progress.inputValue(); await page.waitForTimeout(100); assert.equal(await progress.inputValue(), stopped);
      for (const theme of ['light', 'dark']) { await page.evaluate(theme => document.documentElement.dataset.theme = theme, theme); await page.locator('figure').screenshot({ path: path.join(output, `chromium-${theme}.png`) }); }
      await page.setViewportSize({ width: 375, height: 1100 }); assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth + 1)); await page.locator('figure').screenshot({ path: path.join(output, `chromium-mobile.png`) });
      await inputs.nth(0).focus(); await page.keyboard.press('ArrowRight'); assert.equal(await inputs.nth(0).inputValue(), '0.05');
      await page.emulateMedia({ media: 'print' }); assert.ok(await page.locator('.figure-preview').isVisible()); assert.deepEqual(errors, []); await page.close();
      const offline = await browser.newPage({ javaScriptEnabled: false }); await offline.goto(`${base}/index.html`); assert.ok(await offline.locator('.figure-preview').isVisible()); await offline.close();
    }
    console.log('Algebra figure browser checks passed:', output);
  } finally { await browser.close(); await new Promise(resolve => server.close(resolve)); }
})().catch(error => { console.error(error); process.exitCode = 1; server.close(); });
