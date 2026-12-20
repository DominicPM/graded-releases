'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-residual-automaton-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/computation'), path.join(output, 'assets/diagrams/computation'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/computation/residual-automaton.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><title>Residual automaton regression</title></head><body><main>
<figure class="diagram"><div id="automaton" class="interactive-figure" data-script="assets/diagrams/computation/residual-automaton.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Accessibility, duplicate continuation languages and the reduced parity quotient.</figcaption></figure>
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
const traces = { '101100': [0,1,1,2,3,3,3], '111111': [0,1,2,3,0,1,2], '110011': [0,1,2,2,2,3,0], '000000': [0,0,0,0,0,0,0] };
const snapshot = host => host.locator('[data-automaton-state]').evaluate(element => JSON.parse(element.dataset.automatonState));
const check = async (host, word, stage, suffix = '') => {
  const q = traces[word][stage], parity = q % 2, accepted = (parity + (suffix === '1' ? 1 : 0)) % 2 === 0;
  assert.deepEqual(await snapshot(host), { stage, word, prefix: word.slice(0, stage), q, parity, suffix, accepted });
  assert.match(await host.textContent(), new RegExp(`q${q} ↦ R_${parity ? 'odd' : 'even'}`));
  assert.equal(await host.locator('.figure-stage svg text').filter({ hasText: /^q[0-3]\*$/ }).textContent(), `q${q}*`);
  assert.equal(await host.locator('.figure-stage svg text').filter({ hasText: /^[EO]\*$/ }).textContent(), `${parity ? 'O' : 'E'}*`);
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
        await page.waitForSelector('#automaton.figure-ready');
        const host = page.locator('#automaton'), selects = host.locator('select');
        const progress = host.getByRole('slider', { name: 'Animation progress' });
        for (const word of Object.keys(traces)) {
          await selects.nth(0).selectOption(word); await selects.nth(1).selectOption(''); await check(host, word, 0);
          for (let k = 1; k <= 6; k++) { await host.getByRole('button', { name: 'Read next symbol' }).click(); await check(host, word, k); }
          for (const suffix of ['', '1', '11', '101']) { await selects.nth(1).selectOption(suffix); await check(host, word, 6, suffix); }
          await host.getByRole('button', { name: 'Reset animation' }).click(); await check(host, word, 0, '101');
        }
        await selects.nth(0).selectOption('101100'); await selects.nth(1).selectOption('1');
        for (let k = 0; k <= 6; k++) { await range(progress, Math.ceil(k / 6 * 1000) / 1000); await check(host, '101100', k, '1'); }
        assert.equal(await host.locator('.figure-stage svg path[stroke-width="3.5"]').count(), 2); // Exactly one last transition per recogniser.
        assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);
        await host.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${theme}-${width}.png`) });
        await progress.focus(); await page.keyboard.press('Home'); await check(host, '101100', 0, '1');
        if (base.startsWith('file:') && theme === 'light' && width === 1100) {
          await host.getByRole('button', { name: 'Play animation' }).click();
          await page.waitForFunction(() => JSON.parse(document.querySelector('[data-automaton-state]').dataset.automatonState).stage === 1);
          await host.getByRole('button', { name: 'Pause animation' }).click();
        }
        await host.getByRole('button', { name: 'Reset animation' }).click(); await check(host, '101100', 0, '1');
        assert.deepEqual(errors, []); assert.deepEqual(external, []); await page.close();
      }
    }
    const reduced = await browser.newPage({ viewport: { width: 390, height: 1050 }, reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/index.html`); await reduced.waitForSelector('#automaton.figure-ready');
    const host = reduced.locator('#automaton');
    await host.getByRole('button', { name: 'Advance animation one step' }).focus();
    for (let k = 1; k <= 6; k++) { await reduced.keyboard.press('Enter'); await check(host, '101100', k); }
    await reduced.emulateMedia({ media: 'print' });
    assert.equal(await reduced.locator('.figure-preview').isVisible(), true); assert.equal(await reduced.locator('.figure-stage').isVisible(), false); await reduced.close();
    const noScript = await browser.newPage({ viewport: { width: 390, height: 1050 }, javaScriptEnabled: false });
    await noScript.goto(`file://${output}/index.html`); assert.equal(await noScript.locator('.figure-preview').isVisible(), true);
    await noScript.locator('.figure-preview').screenshot({ path: path.join(output, 'script-free-390.png') }); await noScript.close();
    console.log(`residual automaton: exact four-word traces, transition/acceptance correspondence, all suffix probes, last-edge highlights, playback/seek/reset, keyboard, themes/mobile, reduced motion and offline/static fallbacks passed; ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
