'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-dijkstra-settling-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/discrete'), path.join(output, 'assets/diagrams/discrete'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/discrete/dijkstra-settling.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><title>Dijkstra settling regression</title></head><body><main>
<figure class="diagram"><div id="dijkstra" class="interactive-figure" data-script="assets/diagrams/discrete/dijkstra-settling.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Actual target-rooted Dijkstra queue occurrences.</figcaption></figure>
</main><script src="assets/figures.js"></script></body></html>`);
const server = http.createServer((req, res) => {
  const file = path.join(output, decodeURIComponent(req.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404).end(); return; }
  const mime = { '.js': 'text/javascript', '.css': 'text/css', '.html': 'text/html', '.svg': 'image/svg+xml' };
  res.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream'); res.end(fs.readFileSync(file));
});
const range = (input, value) => input.evaluate((element, position) => {
  element.value = String(position); element.dispatchEvent(new Event('input', { bubbles: true }));
}, value);
// Independent all-pairs distances certify settled labels; explicit occurrence traces
// below check list order and retained alternatives, rather than another queue algorithm.
const vertices = ['s', 'c', 'a', 'b', 't'];
const edges = { ta: ['t', 'a', 2], tb: ['t', 'b', 5], ab: ['a', 'b', 1], ac: ['a', 'c', 4], bc: ['b', 'c', 1], cs: ['c', 's', 3], as: ['a', 's', 10] };
const distances = vertices.map((_, i) => vertices.map((_, j) => i === j ? 0 : Infinity));
for (const [a, b, cost] of Object.values(edges)) distances[vertices.indexOf(a)][vertices.indexOf(b)] = distances[vertices.indexOf(b)][vertices.indexOf(a)] = cost;
for (let k = 0; k < 5; k++) for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) distances[i][j] = Math.min(distances[i][j], distances[i][k] + distances[k][j]);
const expectedPending = [
  ['t:0:'], ['a:2:ta', 'b:5:tb'], ['b:5:tb', 'b:3:ab,ta', 'c:6:ac,ta', 's:12:as,ta'],
  ['c:6:ac,ta', 's:12:as,ta', 'c:4:bc,ab,ta'], ['s:12:as,ta', 's:7:cs,bc,ab,ta'], []
];
const expectedSettled = ['t:0:', 'a:2:ta', 'b:3:ab,ta', 'c:4:bc,ab,ta', 's:7:cs,bc,ab,ta'];
const records = (host, kind) => host.locator(`[data-records="${kind}"] > li[data-vertex]`).evaluateAll(rows => rows.map(row => `${row.dataset.vertex}:${row.dataset.cost}:${row.dataset.edges}`));
const validateWalk = text => {
  const [start, value, list] = text.split(':'); let vertex = start, cost = 0;
  for (const id of list ? list.split(',') : []) {
    const [a, b, weight] = edges[id]; assert.ok(vertex === a || vertex === b);
    vertex = vertex === a ? b : a; cost += weight;
  }
  assert.equal(vertex, 't'); assert.equal(cost, Number(value));
};
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      for (const theme of ['light', 'dark']) for (const width of [1100, 390]) {
        const page = await browser.newPage({ viewport: { width, height: 1050 } });
        const errors = [], external = [];
        page.on('pageerror', error => errors.push(error.message));
        page.on('request', request => { if (!/^(file:|data:|http:\/\/127\.0\.0\.1:)/.test(request.url())) external.push(request.url()); });
        await page.goto(`${base}/index.html`); await page.evaluate(value => { document.documentElement.dataset.theme = value; }, theme);
        await page.waitForSelector('#dijkstra.figure-ready');
        const host = page.locator('#dijkstra'), stage = host.locator('[data-settling-stage]');
        const next = host.getByRole('button', { name: 'Settle one vertex' }), reset = host.getByRole('button', { name: 'Reset animation' });
        const progress = host.getByRole('slider', { name: 'Animation progress' });
        for (let step = 0; step <= 5; step++) {
          assert.equal(await stage.getAttribute('data-settling-stage'), String(step));
          const pending = await records(host, 'pending'), settled = await records(host, 'settled');
          assert.deepEqual(pending, expectedPending[step]);
          assert.deepEqual(settled, expectedSettled.slice(0, step).reverse());
          [...pending, ...settled].forEach(validateWalk);
          for (const text of settled) {
            const [vertex, cost] = text.split(':'); assert.equal(Number(cost), distances[vertices.indexOf(vertex)][4]);
            assert.ok(pending.every(row => !row.startsWith(vertex + ':')));
          }
          if (step === 2) {
            await host.locator('select').selectOption('p:1');
            assert.match(await host.locator('.figure-readout').nth(1).textContent(), /b → a → t.*exact cost 3/);
            assert.match(await host.locator('.figure-readout').nth(1).textContent(), /not yet certified minimum/);
            await host.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${theme}-${width}.png`) });
            await host.locator('select').selectOption('r:0');
            assert.match(await host.locator('.figure-readout').nth(1).textContent(), /t → a → t.*\[ta, ta\].*exact cost 4/);
            assert.match(await host.locator('.figure-readout').nth(1).textContent(), /cost need not be minimum/);
          }
          assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
          if (step < 5) await next.click();
        }
        await reset.click(); assert.equal(await stage.getAttribute('data-settling-stage'), '0');
        await range(progress, .4); assert.equal(await stage.getAttribute('data-settling-stage'), '2');
        assert.deepEqual(await records(host, 'pending'), expectedPending[2]);
        await progress.focus(); await page.keyboard.press('Home'); assert.equal(await stage.getAttribute('data-settling-stage'), '0');
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          await host.getByRole('button', { name: 'Play animation' }).click();
          await page.waitForFunction(() => document.querySelector('[data-settling-stage]').dataset.settlingStage === '1');
          await host.getByRole('button', { name: 'Pause animation' }).click();
        }
        assert.deepEqual(errors, []); assert.deepEqual(external, []); await page.close();
      }
    }
    const reduced = await browser.newPage({ viewport: { width: 390, height: 1050 }, reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/index.html`); await reduced.waitForSelector('#dijkstra.figure-ready');
    const step = reduced.getByRole('button', { name: 'Advance animation one step' }); await step.focus();
    for (let expected = 1; expected <= 5; expected++) {
      await reduced.keyboard.press('Enter'); assert.equal(await reduced.locator('[data-settling-stage]').getAttribute('data-settling-stage'), String(expected));
    }
    await reduced.emulateMedia({ media: 'print' });
    assert.equal(await reduced.locator('.figure-preview').isVisible(), true); assert.equal(await reduced.locator('.figure-stage').isVisible(), false); await reduced.close();
    const noScript = await browser.newPage({ viewport: { width: 390, height: 1050 }, javaScriptEnabled: false });
    await noScript.goto(`file://${output}/index.html`); assert.equal(await noScript.locator('.figure-preview').isVisible(), true);
    await noScript.locator('.figure-preview').screenshot({ path: path.join(output, 'script-free-390.png') }); await noScript.close();
    console.log(`Dijkstra settling: exact occurrence traces, valid walks, independent minimum costs, stale filtering, inspection, playback/seek/reset, keyboard, themes, narrow layout, reduced motion and offline/static fallbacks passed; ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
