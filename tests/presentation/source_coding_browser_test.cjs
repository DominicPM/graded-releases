'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-source-coding-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/information'), path.join(output, 'assets/diagrams/information'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/information/source-coding.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><title>Source coding regression</title></head><body><main>
<figure class="diagram"><div id="coding" class="interactive-figure" data-script="assets/diagrams/information/source-coding.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Entropy, mismatch and logarithmic Kraft slack.</figcaption></figure>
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
const near = (actual, expected) => assert.ok(Math.abs(actual - expected) < 1e-9, `${actual} != ${expected}`);
const metrics = host => host.locator('[data-metrics]').evaluate(element => JSON.parse(element.dataset.metrics));
const check = async (host, expected) => {
  const actual = await metrics(host);
  for (const [key, value] of Object.entries(expected)) near(actual[key], value);
  near(actual.L - actual.H, actual.D + actual.K);
  near(actual.p.reduce((a, b) => a + b, 0), 1); near(actual.r.reduce((a, b) => a + b, 0), 1);
  assert.ok(actual.p.every(value => value >= 0) && actual.r.every(value => value > 0));
  assert.ok(actual.Z <= 1 && actual.D > -1e-10 && actual.K >= 0);
  assert.ok(Object.values(actual).flat().every(Number.isFinite));
};
const checkCode = async (host, expected) => {
  const labels = await host.locator('section > div:first-child').allTextContents();
  const words = labels.map(text => text.match(/→ ([01]+) /)[1]);
  assert.deepEqual(words, expected);
  assert.ok(words.every((word, i) => words.every((other, j) => i === j || !other.startsWith(word))));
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
        await page.waitForSelector('#coding.figure-ready');
        const host = page.locator('#coding'), select = host.locator('select'), sliders = host.locator('.figure-slider input');
        const match = host.getByRole('button', { name: 'Match source to length weights' });
        const progress = host.getByRole('slider', { name: 'Animation progress' });
        // Analytic reference values for actual three-word codes, independent of the bar calculation.
        await checkCode(host, ['0', '10', '11']);
        await check(host, { H: 1, L: 2, D: 1, K: 0, Z: 1 });
        await match.click(); await check(host, { H: 1.5, L: 1.5, D: 0, K: 0, Z: 1 });
        await select.selectOption('1'); await checkCode(host, ['00', '01', '1']); await check(host, { H: 1.5, L: 1.75, D: .25, K: 0, Z: 1 });
        await match.click(); await check(host, { H: 1.5, L: 1.5, D: 0, K: 0, Z: 1 });
        await select.selectOption('2'); await checkCode(host, ['000', '001', '010']); await check(host, { H: 1.5, L: 3, D: Math.log2(3) - 1.5, K: 3 - Math.log2(3), Z: 3 / 8 });
        await match.click(); await check(host, { H: Math.log2(3), L: 3, D: 0, K: 3 - Math.log2(3), Z: 3 / 8 });
        assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
        await host.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${theme}-${width}.png`) });
        await range(sliders.nth(0), 1); await check(host, { H: 0, L: 3, D: Math.log2(3), K: 3 - Math.log2(3) });
        await range(sliders.nth(1), 0); await check(host, { H: 0, L: 3, D: Math.log2(3) });
        await range(sliders.nth(0), 0); await check(host, { H: 0, L: 3, D: Math.log2(3) });
        await range(progress, .5); near((await metrics(host)).p[0], .5);
        await progress.focus(); await page.keyboard.press('Home'); near((await metrics(host)).p[0], 0);
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          await host.getByRole('button', { name: 'Play animation' }).click();
          await page.waitForFunction(() => JSON.parse(document.querySelector('[data-metrics]').dataset.metrics).p[0] > .05);
          await host.getByRole('button', { name: 'Pause animation' }).click();
        }
        await host.getByRole('button', { name: 'Reset animation' }).click(); near((await metrics(host)).p[0], 0);
        assert.deepEqual(errors, []); assert.deepEqual(external, []); await page.close();
      }
    }
    const reduced = await browser.newPage({ viewport: { width: 390, height: 1050 }, reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/index.html`); await reduced.waitForSelector('#coding.figure-ready');
    await reduced.getByRole('button', { name: 'Advance animation one step' }).focus();
    await reduced.keyboard.press('Enter'); near((await metrics(reduced.locator('#coding'))).p[0], .1);
    await reduced.emulateMedia({ media: 'print' });
    assert.equal(await reduced.locator('.figure-preview').isVisible(), true); assert.equal(await reduced.locator('.figure-stage').isVisible(), false); await reduced.close();
    const noScript = await browser.newPage({ viewport: { width: 390, height: 1050 }, javaScriptEnabled: false });
    await noScript.goto(`file://${output}/index.html`); assert.equal(await noScript.locator('.figure-preview').isVisible(), true);
    await noScript.locator('.figure-preview').screenshot({ path: path.join(output, 'script-free-390.png') }); await noScript.close();
    console.log(`source coding: analytic entropy/length/divergence references, all prefix books, zero weights, matching sources, Kraft mass3/8, playback/seek/reset, keyboard, themes, narrow layout, reduced motion and offline/static fallbacks passed; ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
