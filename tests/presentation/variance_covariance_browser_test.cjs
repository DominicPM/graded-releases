'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-variance-covariance-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/analysis'), path.join(output, 'assets/diagrams/analysis'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/analysis/variance-covariance.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><title>Variance and covariance regression</title></head><body><main>
<figure class="diagram"><div id="variance" class="interactive-figure" data-script="assets/diagrams/analysis/variance-covariance.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Covariance corrections and dependent uncorrelated variables.</figcaption></figure>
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
const moments = host => host.locator('[data-moments]').evaluate(element => JSON.parse(element.dataset.moments));
const check = async (host, expected) => {
  const actual = await moments(host);
  for (const [key, value] of Object.entries(expected)) {
    if (typeof value === 'boolean') assert.equal(actual[key], value); else near(actual[key], value);
  }
  near(actual.points.reduce((sum, row) => sum + row.p, 0), 1);
  assert.ok(actual.points.every(row => Number.isFinite(row.p) && row.p >= 0));
  near(actual.varianceSum, actual.varianceX + actual.varianceY + 2 * actual.covariance);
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
        await page.waitForSelector('#variance.figure-ready');
        const host = page.locator('#variance'), select = host.locator('select'), coupling = host.locator('.figure-slider input');
        const progress = host.getByRole('slider', { name: 'Animation progress' });
        // Analytic Bernoulli coupling moments, without duplicating the figure's finite sums.
        for (const t of [0, .25, .5, .75, 1]) {
          await range(coupling, t);
          await check(host, { meanX: .5, meanY: .5, varianceX: .25, varianceY: .25,
            covariance: (2 * t - 1) / 4, varianceSum: t, independent: t === .5 });
          if ((t === 0 || t === 1) && base.startsWith('file:') && width === 390) await host.screenshot({ path: path.join(output, `bernoulli-${t}-${theme}-390.png`) });
        }
        await host.getByRole('button', { name: 'Independent example' }).click(); near((await moments(host)).t, .5);
        await select.selectOption('1');
        // Same marginals and zero covariance survive every mixture; a singleton event detects dependence.
        for (const t of [0, .25, .5, .75, 1]) {
          await range(coupling, t);
          await check(host, { meanX: 0, meanY: 2 / 3, varianceX: 2 / 3, varianceY: 2 / 9,
            covariance: 0, varianceSum: 8 / 9, joint: (1 + 2 * t) / 9, product: 1 / 9, independent: t === 0 });
        }
        await host.getByRole('button', { name: 'Fully dependent endpoint' }).click();
        assert.match(await host.locator('[role="status"]').textContent(), /Uncorrelated but dependent/);
        assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
        await host.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${theme}-${width}.png`) });
        await range(progress, .25); near((await moments(host)).t, .25);
        await progress.focus(); await page.keyboard.press('Home'); near((await moments(host)).t, 0);
        await host.getByRole('button', { name: 'Independent example' }).click(); assert.equal((await moments(host)).independent, true);
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          await host.getByRole('button', { name: 'Play animation' }).click();
          await page.waitForFunction(() => JSON.parse(document.querySelector('[data-moments]').dataset.moments).t > .05);
          await host.getByRole('button', { name: 'Pause animation' }).click();
        }
        await host.getByRole('button', { name: 'Reset animation' }).click(); near((await moments(host)).t, 0);
        assert.deepEqual(errors, []); assert.deepEqual(external, []); await page.close();
      }
    }
    const reduced = await browser.newPage({ viewport: { width: 390, height: 1050 }, reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/index.html`); await reduced.waitForSelector('#variance.figure-ready');
    await reduced.getByRole('button', { name: 'Advance animation one step' }).focus();
    await reduced.keyboard.press('Enter'); near((await moments(reduced.locator('#variance'))).t, .1);
    await reduced.emulateMedia({ media: 'print' });
    assert.equal(await reduced.locator('.figure-preview').isVisible(), true); assert.equal(await reduced.locator('.figure-stage').isVisible(), false); await reduced.close();
    const noScript = await browser.newPage({ viewport: { width: 390, height: 1050 }, javaScriptEnabled: false });
    await noScript.goto(`file://${output}/index.html`); assert.equal(await noScript.locator('.figure-preview').isVisible(), true);
    await noScript.locator('.figure-preview').screenshot({ path: path.join(output, 'script-free-390.png') }); await noScript.close();
    console.log(`variance/covariance: analytic signed corrections, all zero-covariance mixtures, explicit dependence witnesses, exact moments/no sampling, playback/seek/reset, keyboard, themes, mobile, reduced motion and offline/static fallbacks passed; ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
