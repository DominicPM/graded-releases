'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-key-reuse-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/libraries/cryptography/assets/diagrams/cryptography'), path.join(output, 'assets/diagrams/cryptography'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/cryptography/key-reuse.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><title>Uniform marginals and reused pad regression</title></head><body><main>
<figure class="diagram"><div id="reuse" class="interactive-figure" data-script="assets/diagrams/cryptography/key-reuse.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Exact plaintext posteriors under reused and independent uniform masks.</figcaption></figure>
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
const snapshot = host => host.locator('[data-key-reuse-state]').evaluate(element => JSON.parse(element.dataset.keyReuseState));
const verify = actual => {
  const { observation: c, reused, probe: m, total, counts, cipherCount, messageCount, jointCount, posterior } = actual;
  const expected = Array.from({ length: 16 }, (_, p) => !reused || (((p >> 2) ^ (p & 3)) === ((c >> 2) ^ (c & 3))) ? 1 : 0);
  assert.deepEqual(counts, expected); assert.equal(total, reused ? 64 : 256);
  assert.equal(cipherCount, reused ? 4 : 16); assert.equal(messageCount, reused ? 4 : 16);
  assert.equal(jointCount, expected[m]);
  assert.deepEqual(posterior, expected.map(count => !count ? '0' : reused ? '1/4' : '1/16'));
  assert.equal(cipherCount / total, 1 / 16); assert.equal(messageCount / total, 1 / 16);
  assert.equal(counts.reduce((a, b) => a + b, 0), cipherCount);
  if (!reused) assert.equal(jointCount * total, messageCount * cipherCount);
};
const check = async (host, expected) => {
  const actual = await snapshot(host); verify(actual);
  for (const [key, value] of Object.entries(expected)) assert.equal(actual[key], value);
  assert.equal(await host.locator('[data-plaintext-pair][aria-pressed="true"]').count(), 1);
  assert.equal(await host.locator(`[data-plaintext-pair="${actual.probe}"]`).textContent(), actual.posterior[actual.probe]);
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
        await page.waitForSelector('#reuse.figure-ready');
        const host = page.locator('#reuse'), selects = host.locator('select'), progress = host.getByRole('slider', { name: 'Animation progress' });
        await check(host, { observation: 0, reused: true, probe: 0 });
        for (const mode of ['reused', 'fresh']) {
          await selects.nth(0).selectOption(mode);
          for (let c = 0; c < 16; c++) { await selects.nth(1).selectOption(String(c)); await check(host, { observation: c, reused: mode === 'reused' }); }
        }
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          const all = await host.evaluate(element => {
            const [mode, observation] = element.querySelectorAll('select'), values = [];
            const set = (input, value) => { input.value = value; input.dispatchEvent(new Event('change', { bubbles: true })); };
            for (const law of ['reused', 'fresh']) {
              set(mode, law);
              for (let c = 0; c < 16; c++) {
                set(observation, String(c));
                for (let m = 0; m < 16; m++) { element.querySelector(`[data-plaintext-pair="${m}"]`).click(); values.push(JSON.parse(element.querySelector('[data-key-reuse-state]').dataset.keyReuseState)); }
              }
            }
            return values;
          });
          assert.equal(all.length, 512); all.forEach(verify);
        }
        await host.getByRole('button', { name: 'Show zero joint entry' }).click();
        await check(host, { observation: 2, reused: true, probe: 0, jointCount: 0 });
        assert.match(await host.locator('[role="status"]').textContent(), /joint entry is zero while both marginals are positive/);
        assert.match(await host.textContent(), /joint P\(M=m,C=c\)=0. Marginal product=1\/256/);
        assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
        await host.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${theme}-${width}.png`) });
        await selects.nth(0).selectOption('fresh'); await check(host, { observation: 2, reused: false, probe: 0 });
        if (base.startsWith('file:') && width === 390) await host.screenshot({ path: path.join(output, `fresh-${theme}-390.png`) });
        await host.locator('[data-plaintext-pair="2"]').focus(); await page.keyboard.press('Enter'); await check(host, { probe: 2 });
        await range(progress, .2); await check(host, { observation: 3 });
        await progress.focus(); await page.keyboard.press('Home'); await check(host, { observation: 0 });
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          await host.getByRole('button', { name: 'Play animation' }).click();
          await page.waitForFunction(() => JSON.parse(document.querySelector('[data-key-reuse-state]').dataset.keyReuseState).observation === 1);
          await host.getByRole('button', { name: 'Pause animation' }).click();
        }
        await host.getByRole('button', { name: 'Reset animation' }).click(); await check(host, { observation: 0, reused: false, probe: 2 });
        await host.getByRole('button', { name: 'Next observation' }).click(); await check(host, { observation: 1 });
        assert.deepEqual(errors, []); assert.deepEqual(external, []); await page.close();
      }
    }
    const reduced = await browser.newPage({ viewport: { width: 390, height: 1050 }, reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/index.html`); await reduced.waitForSelector('#reuse.figure-ready');
    const host = reduced.locator('#reuse'); await host.getByRole('button', { name: 'Advance animation one step' }).focus();
    for (let c = 1; c <= 3; c++) { await reduced.keyboard.press('Enter'); await check(host, { observation: c }); }
    await reduced.emulateMedia({ media: 'print' });
    assert.equal(await reduced.locator('.figure-preview').isVisible(), true); assert.equal(await reduced.locator('.figure-stage').isVisible(), false); await reduced.close();
    const noScript = await browser.newPage({ viewport: { width: 390, height: 1050 }, javaScriptEnabled: false });
    await noScript.goto(`file://${output}/index.html`); assert.equal(await noScript.locator('.figure-preview').isVisible(), true);
    await noScript.locator('.figure-preview').screenshot({ path: path.join(output, 'script-free-390.png') }); await noScript.close();
    console.log(`reused pad: all 512 mode/observation/probe triples, exact outcome counts/posteriors/marginals, zero joint witness, independent-key factorisation, playback/seek/reset, keyboard, themes/mobile, reduced motion and offline/static fallbacks passed; ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
