'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-breadth-first-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/discrete'), path.join(output, 'assets/diagrams/discrete'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/discrete/breadth-first.svg'), 'utf8').replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"></head><body><main><figure class="diagram"><div id="bfs" class="interactive-figure" data-script="assets/diagrams/discrete/breadth-first.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Breadth-first layers and shortest witnesses</figcaption></figure></main><script src="assets/figures.js"></script></body></html>`);
const server = http.createServer((req, res) => {
  const file = path.join(output, decodeURIComponent(req.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404).end(); return; }
  const mime = { '.js': 'text/javascript', '.css': 'text/css', '.html': 'text/html', '.svg': 'image/svg+xml' };
  res.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream'); res.end(fs.readFileSync(file));
});
const edges = [[0, 1], [0, 2], [1, 3], [2, 3], [2, 4], [3, 5], [4, 5]], names = ['s', 'a', 'b', 'c', 'd', 'e', 'z'];
// Independent all-pairs closure, rather than repeating the figure's frontier computation.
const distances = names.map((_, a) => names.map((_, b) => a === b ? 0 : Infinity));
for (const [a, b] of edges) distances[a][b] = distances[b][a] = 1;
for (let k = 0; k < names.length; k++) for (let a = 0; a < names.length; a++) for (let b = 0; b < names.length; b++) distances[a][b] = Math.min(distances[a][b], distances[a][k] + distances[k][b]);
const range = (locator, value) => locator.evaluate((input, n) => { input.value = String(n); input.dispatchEvent(new Event('input', { bubbles: true })); }, value);
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1100, height: 1050 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/index.html`); await page.waitForSelector('#bfs.figure-ready');
      const inputs = page.locator('.figure-slider input');
      for (let n = 0; n <= 4; n++) {
        await range(inputs.nth(0), n);
        const expectedVisited = names.filter((_, v) => distances[0][v] <= n).join(', ');
        const expectedFrontier = names.filter((_, v) => distances[0][v] === n).join(', ');
        const readout = await page.locator('.figure-readout').first().textContent();
        assert.ok(readout.includes(`Visited: [${expectedVisited}]`), readout);
        assert.ok(readout.includes(`Frontier: [${expectedFrontier}]`), readout);
        for (let target = 0; target < names.length; target++) {
          await range(inputs.nth(1), target);
          const display = await page.locator('.figure-readout').nth(1).textContent();
          if (distances[0][target] > n) { assert.match(display, /no stored path/); continue; }
          const match = display.match(/path \[([^\]]*)\], length (\d+)/); assert.ok(match, display);
          const pathEdges = match[1] ? match[1].split(', ').map(edge => Number(edge.slice(1)) - 1) : [];
          assert.equal(pathEdges.length, distances[0][target]); assert.equal(Number(match[2]), pathEdges.length);
          let current = 0;
          for (const edge of pathEdges) { const [a, b] = edges[edge]; assert.ok(current === a || current === b); current = current === a ? b : a; }
          assert.equal(current, target, display);
        }
      }
      await range(inputs.nth(0), 0); await range(inputs.nth(1), 5);
      await page.locator('.figure-playback button').first().click();
      await page.waitForFunction(() => document.querySelector('.figure-readout').textContent.startsWith('Layer 1'));
      const pointSizes = await page.evaluate(() => Object.values(JXG.boards)[0].objectsList.filter(object => object.elType === 'point').map(point => JXG.evaluate(point.visProp.size)));
      assert.equal(pointSizes.filter(size => size === 7).length, 2, 'Play changes rendered frontier markers');
      await page.locator('.figure-playback button').nth(1).click();
      assert.match(await page.locator('.figure-readout').first().textContent(), /^Layer 0/);
      await page.emulateMedia({ reducedMotion: 'reduce' }); await page.waitForFunction(() => document.querySelector('.figure-playback button').textContent === 'Step');
      for (let layer = 1; layer <= 4; layer++) {
        await page.locator('.figure-playback button').first().click();
        assert.match(await page.locator('.figure-readout').first().textContent(), new RegExp(`^Layer ${layer}\\.`), 'Every reduced-motion Step advances exactly one mathematical layer');
        const progress = await page.locator('input[aria-label="Animation progress"]').inputValue();
        await page.waitForTimeout(150); assert.equal(await page.locator('input[aria-label="Animation progress"]').inputValue(), progress);
      }
      await range(inputs.nth(0), 2); await range(inputs.nth(1), 3);
      for (const theme of ['light', 'dark']) {
        await page.evaluate(theme => { document.documentElement.dataset.theme = theme; }, theme);
        await page.screenshot({ path: path.join(output, `chromium-${theme}.png`), fullPage: true });
      }
      await page.setViewportSize({ width: 375, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth + 1));
      await inputs.nth(0).focus(); await page.keyboard.press('ArrowRight'); assert.match(await page.locator('.figure-readout').first().textContent(), /^Layer 3/);
      await page.emulateMedia({ media: 'print' }); assert.ok(await page.locator('.figure-preview').isVisible());
      assert.deepEqual(errors, []); await page.close();
      const offline = await browser.newPage({ javaScriptEnabled: false }); await offline.goto(`${base}/index.html`); assert.ok(await offline.locator('.figure-preview').isVisible()); await offline.close();
    }
    console.log('Breadth-first browser checks passed:', output);
  } finally { await browser.close(); await new Promise(resolve => server.close(resolve)); }
})().catch(error => { console.error(error); process.exitCode = 1; server.close(); });
