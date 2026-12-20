'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');
const { pathToFileURL } = require('node:url');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-category-figures-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/category'), path.join(output, 'assets/diagrams/category'), { recursive: true });
const figure = id => {
  const preview = fs.readFileSync(path.join(output, 'assets/diagrams/category/product-mediator.svg'), 'utf8')
    .replace('<svg ', '<svg class="figure-preview" ')
    .replace(/id="(title|desc)"/g, (_, name) => `id="${id}-${name}"`)
    .replace('aria-labelledby="title desc"', `aria-labelledby="${id}-title ${id}-desc"`);
  return `<figure class="diagram"><div id="${id}" class="interactive-figure" data-script="assets/diagrams/category/product-mediator.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>A unique finite-set product mediator.</figcaption></figure>`;
};
fs.mkdirSync(path.join(output, 'nested'));
fs.writeFileSync(path.join(output, 'nested/index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><base href="../"><link rel="stylesheet" href="assets/site.css"></head><body><main>${figure('product')}${figure('duplicate')}</main><script src="assets/figures.js"></script></body></html>`);
const mime = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml', '.woff2': 'font/woff2' };
const server = http.createServer((req, res) => {
  const file = path.join(output, decodeURIComponent(req.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404).end(); return; }
  res.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream');
  res.end(fs.readFileSync(file));
});
const range = (locator, value) => locator.evaluate((input, n) => { input.value = String(n); input.dispatchEvent(new Event('input', { bubbles: true })); }, value);
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [pathToFileURL(output).href, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1100, height: 1000 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/nested/index.html`);
      const host = page.locator('#product'), duplicate = page.locator('#duplicate');
      for (const figure of [host, duplicate]) { await figure.scrollIntoViewIfNeeded(); await figure.locator('.figure-stage').waitFor({ state: 'visible' }); }
      await host.scrollIntoViewIfNeeded();
      const slider = host.locator('input[type=range]'), readout = host.locator('.figure-readout');
      assert.equal(await slider.inputValue(), '0', 'mounting does not advance the candidate');
      const counts = { both: 0, firstOnly: 0, secondOnly: 0, neither: 0 };
      for (let n = 0; n < 64; n++) {
        await range(slider, n);
        const values = [n % 4, Math.floor(n / 4) % 4, Math.floor(n / 16) % 4];
        const first = values.every((v, i) => Math.floor(v / 2) === [0, 1, 1][i]);
        const second = values.every((v, i) => v % 2 === [1, 0, 1][i]);
        const text = await readout.textContent();
        assert.equal(text.includes('πA ∘ u = f ✓'), first, text);
        assert.equal(text.includes('πB ∘ u = g ✓'), second, text);
        // Check actual drawn endpoints as well as the mathematical readout.
        const paths = await host.locator('.figure-stage svg path[stroke-dasharray]').evaluateAll(nodes => nodes.map(n => n.getAttribute('d')));
        assert.equal(paths.length, 3);
        for (let i = 0; i < 3; i++) {
          const [x, y] = [[380, 110], [535, 110], [380, 270], [535, 270]][values[i]];
          assert.ok(paths[i].endsWith(`${x - 13} ${y}`), `candidate ${n}, source ${i}: ${paths[i]}`);
        }
        counts[first ? (second ? 'both' : 'firstOnly') : (second ? 'secondOnly' : 'neither')]++;
      }
      assert.deepEqual(counts, { both: 1, firstOnly: 7, secondOnly: 7, neither: 49 });
      assert.equal(await duplicate.locator('input[type=range]').inputValue(), '0', 'occurrences retain independent state');
      await host.getByRole('button', { name: 'Use the forced mediator' }).focus(); await page.keyboard.press('Enter');
      assert.equal(await slider.inputValue(), '57'); assert.match(await readout.textContent(), /Both triangles commute/);
      await slider.focus(); await page.keyboard.press('ArrowRight'); assert.equal(await slider.inputValue(), '58');
      await host.getByRole('button', { name: 'Reset candidate' }).focus(); await page.keyboard.press('Enter'); assert.equal(await slider.inputValue(), '0');
      await host.getByRole('button', { name: 'Use the forced mediator' }).click();
      for (const theme of ['light', 'dark']) {
        await page.evaluate(theme => { document.documentElement.dataset.theme = theme; }, theme);
        await page.evaluate(() => document.fonts.ready);
        const style = await host.evaluate(host => {
          const stage = host.querySelector('.figure-stage'), label = stage.querySelector('svg text');
          const sample = document.createElement('span'); sample.style.background = 'var(--card)'; stage.append(sample);
          const expectedBackground = getComputedStyle(sample).backgroundColor; sample.remove();
          return { surface: getComputedStyle(stage).backgroundColor, expectedBackground, ink: getComputedStyle(document.body).color,
            label: getComputedStyle(label).fill, font: getComputedStyle(label).fontFamily,
            radius: parseFloat(getComputedStyle(stage.querySelector('button')).borderRadius) };
        });
        assert.equal(style.surface, style.expectedBackground); assert.equal(style.label, style.ink);
        assert.ok(style.font.includes('Source Serif 4')); assert.ok(style.radius > 20);
        await host.screenshot({ path: path.join(output, `${base.startsWith('file:') ? 'file' : 'http'}-${theme}.png`) });
      }
      await page.setViewportSize({ width: 390, height: 1000 });
      await page.waitForFunction(() => document.querySelector('#product .figure-stage svg').getAttribute('viewBox') === '0 0 400 350');
      assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true, 'no mobile overflow');
      await host.screenshot({ path: path.join(output, 'mobile.png') });
      await page.setViewportSize({ width: 1100, height: 1000 });
      await page.waitForFunction(() => document.querySelector('#product .figure-stage svg').getAttribute('viewBox') === '0 0 640 350');
      assert.equal(await slider.inputValue(), '57', 'resize preserves the selected mathematical state');
      await page.emulateMedia({ reducedMotion: 'reduce' });
      await host.getByRole('button', { name: 'Reset candidate' }).click();
      await host.getByRole('button', { name: 'Use the forced mediator' }).click(); assert.equal(await slider.inputValue(), '57');
      await page.emulateMedia({ media: 'print' });
      assert.equal(await host.locator('.figure-preview').isVisible(), true); assert.equal(await host.locator('.figure-stage').isVisible(), false);
      await page.emulateMedia({ media: 'screen' });
      await duplicate.evaluate(node => node.remove()); await page.setViewportSize({ width: 390, height: 1000 });
      await page.evaluate(() => { document.documentElement.dataset.theme = 'light'; });
      await page.waitForTimeout(100); assert.deepEqual(errors, []);
      await page.close();
      const staticPage = await browser.newPage({ javaScriptEnabled: false });
      await staticPage.goto(`${base}/nested/index.html`);
      assert.equal(await staticPage.locator('#product .figure-preview').isVisible(), true);
      assert.equal(await staticPage.locator('#product .figure-stage').isVisible(), false);
      await staticPage.close();
      console.log(`${base.startsWith('file:') ? 'file://' : 'HTTP'}: all 64 candidates, actual arrows, unique mediator, independence, keyboard, themes, responsive resizing, reduced motion, print, cleanup and static fallback passed`);
    }
    console.log(`Browser artefacts: ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
