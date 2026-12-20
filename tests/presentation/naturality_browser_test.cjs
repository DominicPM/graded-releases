'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');
const { pathToFileURL } = require('node:url');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-naturality-figures-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/category'), path.join(output, 'assets/diagrams/category'), { recursive: true });
const figure = id => {
  const preview = fs.readFileSync(path.join(output, 'assets/diagrams/category/naturality.svg'), 'utf8')
    .replace('<svg ', '<svg class="figure-preview" ')
    .replace(/id="(title|desc)"/g, (_, name) => `id="${id}-${name}"`)
    .replace('aria-labelledby="title desc"', `aria-labelledby="${id}-title ${id}-desc"`);
  return `<figure class="diagram"><div id="${id}" class="interactive-figure" data-script="assets/diagrams/category/naturality.js">${preview}<div class="figure-stage" hidden></div></div><figcaption>Naturality requires both composite functions to agree.</figcaption></figure>`;
};
fs.mkdirSync(path.join(output, 'nested'));
fs.writeFileSync(path.join(output, 'nested/index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><base href="../"><link rel="stylesheet" href="assets/site.css"></head><body><main>${figure('naturality')}${figure('duplicate')}</main><script src="assets/figures.js"></script></body></html>`);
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
      const host = page.locator('#naturality'), duplicate = page.locator('#duplicate');
      for (const figure of [host, duplicate]) { await figure.scrollIntoViewIfNeeded(); await figure.locator('.figure-stage').waitFor({ state: 'visible' }); }
      await host.scrollIntoViewIfNeeded();
      const aChoices = host.getByRole('group', { name: 'Component at a', exact: true });
      const bChoices = host.getByRole('group', { name: 'Component at b', exact: true });
      const input = host.locator('.figure-slider input'), scrub = host.getByRole('slider', { name: 'Animation progress' });
      const status = host.locator('.figure-readout');
      const names = ['Constant 0', 'Identity', 'Swap', 'Constant 1'];
      const maps = [() => 0, x => x, x => 1 - x, () => 1];
      assert.equal(await scrub.inputValue(), '0', 'the animation starts paused');
      await page.waitForTimeout(100); assert.equal(await scrub.inputValue(), '0', 'no autoplay');
      const counts = { natural: 0, isomorphism: 0, bijectiveButNotNatural: 0 };
      for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) {
        await aChoices.getByRole('button', { name: names[a], exact: true }).click();
        await bChoices.getByRole('button', { name: names[b], exact: true }).click();
        const natural = [0, 1].every(x => maps[b](1 - x) === maps[a](x));
        const bijective = [1, 2].includes(a) && [1, 2].includes(b);
        const text = await status.textContent();
        assert.equal(text.includes('Naturality: both inputs agree.'), natural);
        assert.equal(text.includes('Both components are bijective.'), bijective);
        assert.equal(text.includes('This family is a natural isomorphism.'), natural && bijective);
        if (natural) counts.natural++;
        if (natural && bijective) counts.isomorphism++;
        if (!natural && bijective) counts.bijectiveButNotNatural++;
        for (const x of [0, 1]) {
          await range(input, x);
          const values = await host.locator('svg text[data-value]').allTextContents();
          assert.deepEqual(values, [x, 1 - x, maps[b](1 - x), x, maps[a](x), maps[a](x)].map(String),
            `actual displayed functions for family ${a},${b} at input ${x}`);
          assert.equal(await scrub.inputValue(), '0', 'parameter changes restart the trace without playing');
        }
      }
      assert.deepEqual(counts, { natural: 4, isomorphism: 2, bijectiveButNotNatural: 2 });
      assert.match(await duplicate.locator('.figure-readout').textContent(), /Naturality fails/);
      assert.equal(await duplicate.getByRole('group', { name: 'Component at b', exact: true }).getByRole('button', { name: 'Identity', exact: true }).getAttribute('aria-pressed'), 'true');
      await aChoices.getByRole('button', { name: 'Identity', exact: true }).click();
      await bChoices.getByRole('button', { name: 'Identity', exact: true }).click();
      assert.match(await status.textContent(), /Both components are bijective/);
      assert.match(await status.textContent(), /not a natural transformation/);
      await host.getByRole('button', { name: 'Fill compatible ηb', exact: true }).focus(); await page.keyboard.press('Enter');
      assert.equal(await bChoices.getByRole('button', { name: 'Swap', exact: true }).getAttribute('aria-pressed'), 'true');
      assert.match(await status.textContent(), /This family is a natural isomorphism/);
      await range(input, 0); await input.focus(); await page.keyboard.press('ArrowRight'); assert.equal(await input.inputValue(), '1');
      // Play must change a real SVG marker, rather than merely its readout.
      const marker = host.locator('circle[data-trace="upper"]');
      const initialX = Number(await marker.getAttribute('cx'));
      await host.locator('.figure-play').click();
      await page.waitForFunction(() => Number(document.querySelector('#naturality circle[data-trace="upper"]').getAttribute('cx')) > 100);
      assert.ok(Number(await marker.getAttribute('cx')) > initialX + 20);
      await host.getByRole('button', { name: 'Reset animation' }).click();
      assert.equal(Number(await marker.getAttribute('cx')), initialX);
      await page.emulateMedia({ reducedMotion: 'reduce' });
      await page.waitForFunction(() => document.querySelector('#naturality .figure-play').textContent === 'Step');
      await host.locator('.figure-play').click(); assert.equal(await scrub.inputValue(), '0.5');
      assert.match(await host.locator('.figure-explanation').filter({ hasText: 'Traced input' }).textContent(), /After one map/);
      await page.waitForTimeout(100); assert.equal(await scrub.inputValue(), '0.5', 'manual reduced-motion steps do not autoplay');
      await host.locator('.figure-play').click(); assert.equal(await scrub.inputValue(), '1');
      assert.match(await host.locator('.figure-explanation').filter({ hasText: 'Traced input' }).textContent(), /After both maps/);
      for (const theme of ['light', 'dark']) {
        await page.evaluate(theme => { document.documentElement.dataset.theme = theme; }, theme);
        await page.evaluate(() => document.fonts.ready);
        const style = await host.evaluate(host => {
          const stage = host.querySelector('.figure-stage'), label = stage.querySelector('svg text[data-value]');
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
      await page.waitForFunction(() => document.querySelector('#naturality .figure-stage svg').getAttribute('viewBox') === '0 0 380 340');
      assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true, 'no mobile overflow');
      const labelsFit = await host.locator('.figure-stage svg').evaluate(svg => {
        const box = svg.getBoundingClientRect();
        return [...svg.querySelectorAll('text')].every(label => { const r = label.getBoundingClientRect(); return r.left >= box.left - 1 && r.right <= box.right + 1; });
      });
      assert.equal(labelsFit, true, 'every label fits the compact plot');
      await host.screenshot({ path: path.join(output, 'mobile.png') });
      await aChoices.getByRole('button', { name: 'Constant 0', exact: true }).click();
      await host.getByRole('button', { name: 'Fill compatible ηb', exact: true }).click();
      assert.match(await status.textContent(), /This is natural, but not a natural isomorphism/);
      await page.emulateMedia({ media: 'print' });
      assert.equal(await host.locator('.figure-preview').isVisible(), true); assert.equal(await host.locator('.figure-stage').isVisible(), false);
      await page.emulateMedia({ media: 'screen' });
      await duplicate.evaluate(node => node.remove()); await page.setViewportSize({ width: 1100, height: 1000 });
      await page.evaluate(() => { document.documentElement.dataset.theme = 'light'; });
      await page.waitForTimeout(100); assert.deepEqual(errors, []);
      await page.close();
      const staticPage = await browser.newPage({ javaScriptEnabled: false, viewport: { width: 390, height: 1000 } });
      await staticPage.goto(`${base}/nested/index.html`);
      assert.equal(await staticPage.locator('#naturality .figure-preview').isVisible(), true);
      assert.equal(await staticPage.locator('#naturality .figure-stage').isVisible(), false);
      await staticPage.locator('#naturality').screenshot({ path: path.join(output, 'static-mobile.png') });
      await staticPage.close();
      console.log(`${base.startsWith('file:') ? 'file://' : 'HTTP'}: all 16 families and both inputs, actual function values, naturality versus invertibility, compatible completion, visible playback, reduced-motion steps, independence, keyboard, themes, responsive layout, print, cleanup and static fallback passed`);
    }
    console.log(`Browser artefacts: ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
