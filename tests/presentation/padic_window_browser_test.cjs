'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-padic-window-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/numbers'), path.join(output, 'assets/diagrams/numbers'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/numbers/padic-window.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><title>3-adic finite window regression</title></head><body><main>
<figure class="diagram"><div id="padic" class="interactive-figure" data-script="assets/diagrams/numbers/padic-window.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Finite integer intersections of rational 3-adic balls.</figcaption></figure>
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
const snapshot = host => host.locator('[data-padic-state]').evaluate(element => JSON.parse(element.dataset.padicState));
// Independent oracle: the largest divisor in {1,3,9} determines a nonzero distance.
const norm = (a, b) => a === b ? '0' : Math.abs(a - b) % 9 === 0 ? '1/9' : Math.abs(a - b) % 3 === 0 ? '1/3' : '1';
const check = async (host, a, b, k) => {
  const actual = await snapshot(host);
  const expected = Array.from({ length: 27 }, (_, n) => n).filter(n => ((n % (3 ** k)) === (a % (3 ** k))));
  assert.deepEqual(actual, { depth: k, centre: a, probe: b, selected: expected, norm: norm(a, b), inside: expected.includes(b) });
  assert.equal(expected.length, 27 / 3 ** k);
  assert.equal(await host.locator('[data-integer][data-selected="true"]').count(), expected.length);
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
        await page.waitForSelector('#padic.figure-ready');
        const host = page.locator('#padic'), sliders = host.locator('.figure-slider input');
        const progress = host.getByRole('slider', { name: 'Animation progress' });
        await check(host, 0, 9, 0);
        for (let k = 1; k <= 3; k++) { await host.getByRole('button', { name: 'Next depth' }).click(); await check(host, 0, 9, k); }
        assert.match(await host.locator('[role="status"]').textContent(), /finite-window intersection.*full rational ball is infinite/);
        await range(progress, 2 / 3); // Native slider step rounds to .667; discrete depth remains exactly 2.
        await check(host, 0, 9, 2);
        assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
        await host.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${theme}-${width}.png`) });
        for (const [a, b] of [[0, 1], [0, 3], [0, 9], [0, 0], [13, 22], [26, 26], [26, 0]]) {
          await range(sliders.nth(0), a); await range(sliders.nth(1), b);
          for (let k = 0; k <= 3; k++) { await range(progress, Math.ceil(k / 3 * 1000) / 1000); await check(host, a, b, k); }
        }
        // Exhaust every centre and probe at depth 2 against the independent modular/divisor oracle.
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          await range(progress, 2 / 3);
          const cases = await host.evaluate(element => {
            const inputs = element.querySelectorAll('.figure-slider input'), values = [];
            const set = (input, value) => { input.value = String(value); input.dispatchEvent(new Event('input', { bubbles: true })); };
            for (let a = 0; a < 27; a++) {
              set(inputs[0], a);
              for (let b = 0; b < 27; b++) { set(inputs[1], b); values.push(JSON.parse(element.querySelector('[data-padic-state]').dataset.padicState)); }
            }
            return values;
          });
          for (const actual of cases) {
            assert.equal(actual.norm, norm(actual.centre, actual.probe));
            assert.deepEqual(actual.selected, Array.from({ length: 27 }, (_, n) => n).filter(n => n % 9 === actual.centre % 9));
            assert.equal(actual.inside, actual.probe % 9 === actual.centre % 9);
          }
        }
        await range(progress, 2 / 3); await range(sliders.nth(0), 17); await range(sliders.nth(1), 17); await check(host, 17, 17, 2);
        assert.match(await host.textContent(), /distance is \|0\|₃=0/);
        await sliders.nth(0).focus(); await page.keyboard.press('Home'); await check(host, 0, 17, 2);
        await progress.focus(); await page.keyboard.press('Home'); await check(host, 0, 17, 0);
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          await host.getByRole('button', { name: 'Play animation' }).click();
          await page.waitForFunction(() => JSON.parse(document.querySelector('[data-padic-state]').dataset.padicState).depth === 1);
          await host.getByRole('button', { name: 'Pause animation' }).click();
        }
        await host.getByRole('button', { name: 'Reset animation' }).click(); await check(host, 0, 17, 0);
        assert.deepEqual(errors, []); assert.deepEqual(external, []); await page.close();
      }
    }
    const reduced = await browser.newPage({ viewport: { width: 390, height: 1050 }, reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/index.html`); await reduced.waitForSelector('#padic.figure-ready');
    const host = reduced.locator('#padic');
    await host.getByRole('button', { name: 'Advance animation one step' }).focus();
    for (let k = 1; k <= 3; k++) { await reduced.keyboard.press('Enter'); await check(host, 0, 9, k); }
    await reduced.emulateMedia({ media: 'print' });
    assert.equal(await reduced.locator('.figure-preview').isVisible(), true); assert.equal(await reduced.locator('.figure-stage').isVisible(), false); await reduced.close();
    const noScript = await browser.newPage({ viewport: { width: 390, height: 1050 }, javaScriptEnabled: false });
    await noScript.goto(`file://${output}/index.html`); assert.equal(await noScript.locator('.figure-preview').isVisible(), true);
    await noScript.locator('.figure-preview').screenshot({ path: path.join(output, 'script-free-390.png') }); await noScript.close();
    console.log(`3-adic window: all centre/probe distances, congruence intersections, finite counts, equality, exact stages/playback/seek/reset, keyboard, themes/mobile, reduced motion, offline/static fallbacks passed; ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
