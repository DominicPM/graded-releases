'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-computation-figures-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/computation'), path.join(output, 'assets/diagrams/computation'), { recursive: true });
const preview = fs.readFileSync(path.join(output, 'assets/diagrams/computation/parity-automaton.svg'), 'utf8')
  .replace('<svg ', '<svg class="figure-preview" ');
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><title>Automaton regression</title></head><body><main>
<figure class="diagram"><div id="parity" class="interactive-figure" data-script="assets/diagrams/computation/parity-automaton.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Consume a binary word and split its run.</figcaption></figure>
</main><script src="assets/figures.js"></script></body></html>`);
const mime = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml' };
const server = http.createServer((req, res) => {
  const file = path.join(output, decodeURIComponent(req.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404).end(); return; }
  res.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream');
  res.end(fs.readFileSync(file));
});
// An independent oracle counts ones, rather than reproducing the factory's XOR fold.
const parity = word => [...word].filter(symbol => symbol === '1').length % 2;
const stateName = state => state ? 'odd' : 'even';
const range = (locator, value) => locator.evaluate((input, n) => {
  input.value = String(n); input.dispatchEvent(new Event('input', { bubbles: true }));
}, value);
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1000, height: 850 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/index.html`); await page.waitForSelector('#parity.figure-ready');
      const readout = page.locator('#parity .figure-readout');
      const step = page.getByRole('button', { name: 'Step one symbol', exact: true });
      for (const word of ['10110', '11111', '00000']) {
        await page.getByRole('button', { name: `Read ${word}`, exact: true }).click();
        for (let n = 0; n <= word.length; n++) {
          const text = await readout.innerText();
          assert.ok(text.includes(`consumed ${word.slice(0, n) || 'ε'} | remaining ${word.slice(n) || 'ε'}`));
          assert.ok(text.includes(`current state ${stateName(parity(word.slice(0, n)))}`));
          if (n < word.length) await step.click();
          else assert.ok(text.includes(parity(word) ? '; rejected.' : '; accepted.'));
        }
        for (let n = 0; n <= word.length; n++) {
          await range(page.getByRole('slider', { name: 'Concatenation split' }), n);
          const text = await page.locator('#parity .figure-stage').innerText();
          const middle = stateName(parity(word.slice(0, n))), final = stateName(parity(word));
          assert.ok(text.includes(`Split ${word.slice(0, n) || 'ε'} · ${word.slice(n) || 'ε'}`));
          assert.ok(text.includes(`run(even, whole) = ${final}; run(${middle}, suffix) = ${final}`));
        }
      }
      await page.getByRole('button', { name: 'Read 10110', exact: true }).click();
      await step.focus(); await page.keyboard.press('Enter');
      assert.ok((await readout.innerText()).includes('consumed 1 |'));
      await page.locator('#parity').getByRole('button', { name: 'Reset animation', exact: true }).click();
      assert.ok((await readout.innerText()).includes('consumed ε |'));
      await page.locator('#parity').getByRole('button', { name: 'Play animation', exact: true }).click();
      await page.waitForFunction(() => document.querySelector('#parity .figure-readout').textContent.includes('consumed 1 |'));
      await page.locator('#parity').getByRole('button', { name: 'Pause animation', exact: true }).click();
      const paused = await readout.innerText(); await page.waitForTimeout(1100);
      assert.equal(await readout.innerText(), paused, 'Pause preserves the consumed prefix');
      for (const colourScheme of ['light', 'dark']) {
        await page.emulateMedia({ colorScheme: colourScheme });
        await page.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${colourScheme}.png`) });
      }
      await page.setViewportSize({ width: 390, height: 850 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), 'mobile figure does not overflow');
      await page.emulateMedia({ reducedMotion: 'reduce' });
      await page.locator('#parity').getByRole('button', { name: 'Reset animation', exact: true }).click();
      const reducedStep = page.locator('#parity').getByRole('button', { name: 'Advance animation one step', exact: true });
      for (let n = 1; n <= 5; n++) {
        await reducedStep.click();
        assert.ok((await readout.innerText()).includes(`consumed ${'10110'.slice(0, n)} |`), 'each reduced-motion step consumes exactly one symbol');
      }
      await page.locator('#parity').getByRole('button', { name: 'Reset animation', exact: true }).click();
      await step.click(); assert.ok((await readout.innerText()).includes('consumed 1 |'));
      await page.waitForTimeout(1100); assert.ok((await readout.innerText()).includes('consumed 1 |'), 'reduced motion never autoplays');
      await page.emulateMedia({ media: 'print' });
      assert.ok(await page.locator('#parity .figure-preview').isVisible(), 'printing retains the static model');
      await page.emulateMedia({ media: 'screen', reducedMotion: 'no-preference', colorScheme: 'light' });
      await page.setViewportSize({ width: 1000, height: 850 });
      await page.setViewportSize({ width: 390, height: 850 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
      await page.emulateMedia({ reducedMotion: 'reduce' });
      assert.deepEqual(errors, []); await page.close();
      console.log(`${base}: prefix states, acceptance, concatenation, keyboard, playback, themes, mobile, reduced motion and print passed`);
    }
  } finally { await browser.close(); await new Promise(resolve => server.close(resolve)); }
  console.log(`Browser review files: ${output}`);
})().catch(error => { server.close(); console.error(error); process.exitCode = 1; });
