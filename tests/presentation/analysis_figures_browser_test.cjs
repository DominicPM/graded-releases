'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-analysis-figures-');
const names = ['convergence', 'continuity', 'fejer', 'density'];
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams/analysis'), path.join(output, 'assets/diagrams/analysis'), { recursive: true });
const figure = name => {
  const svg = fs.readFileSync(path.join(output, `assets/diagrams/analysis/${name}.svg`), 'utf8')
    .replaceAll('id="title"', `id="${name}-title"`).replaceAll('id="desc"', `id="${name}-desc"`)
    .replace('aria-labelledby="title desc"', `aria-labelledby="${name}-title ${name}-desc"`)
    .replace('<svg ', '<svg class="figure-preview" ');
  return `<figure class="diagram"><div id="${name}" class="interactive-figure" data-script="assets/diagrams/analysis/${name}.js">${svg}<div class="figure-stage" hidden></div></div><figcaption>${name}</figcaption></figure>`;
};
fs.mkdirSync(path.join(output, 'nested'));
fs.writeFileSync(path.join(output, 'nested/index.html'), `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><base href="../"><link rel="stylesheet" href="assets/site.css"></head><body><main>${names.map(figure).join('')}</main><script src="assets/figures.js"></script></body></html>`);
const mime = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml', '.woff2': 'font/woff2' };
const server = http.createServer((req, res) => {
  const file = path.join(output, decodeURIComponent(req.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404).end(); return; }
  res.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream');
  res.end(fs.readFileSync(file));
});
const range = async (figure, index, value) => figure.locator('.figure-slider input').nth(index).evaluate((input, n) => {
  input.value = String(n); input.dispatchEvent(new Event('input', { bubbles: true }));
}, value);
const ready = async (page, name) => {
  const figure = page.locator(`#${name}`);
  await figure.scrollIntoViewIfNeeded(); await page.waitForSelector(`#${name}.figure-ready`);
  return figure;
};
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  let browser;
  try {
    browser = await launchBrowser();
    for (const [protocol, base] of [['file', `file://${output}`], ['http', `http://127.0.0.1:${server.address().port}`]]) {
      const page = await browser.newPage({ viewport: { width: 1100, height: 1100 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/nested/index.html`);
      const convergence = await ready(page, 'convergence');
      await range(convergence, 1, .05); await range(convergence, 2, .99);
      assert.match(await convergence.locator('.figure-readout').textContent(), /Nₓ = 299 \(beyond/);
      await range(convergence, 1, .2); await range(convergence, 2, .7); await range(convergence, 0, 8);
      assert.match(await convergence.locator('.figure-readout').textContent(), /witness error = 0.5; supremum error = 1/);
      const witness = await page.evaluate(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#convergence'));
        const p = Object.values(board.objects).find(o => o.name === 'W'); return [p.X(), p.Y(), p.rendNode.getAttribute('cx')];
      });
      assert.ok(Math.abs(witness[0] ** 8 - .5) < 1e-12); assert.equal(witness[1], .5);
      // At a narrow viewport the fixed probe and moving witness can nearly coincide.
      await page.setViewportSize({ width: 390, height: 844 });
      await range(convergence, 0, 80); await range(convergence, 2, .99);
      const overlap = await page.evaluate(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#convergence'));
        const rect = name => Object.values(board.objects).find(o => o.name === name).label.rendNode.getBoundingClientRect();
        const p = rect('P'), w = rect('W');
        return p.left < w.right && p.right > w.left && p.top < w.bottom && p.bottom > w.top;
      });
      assert.equal(overlap, false, 'probe and witness labels remain distinct near the discontinuous endpoint');
      await page.setViewportSize({ width: 1100, height: 1100 }); await range(convergence, 2, .7);
      await convergence.getByRole('button', { name: 'Uniform: x/n' }).click(); await range(convergence, 0, 6);
      assert.match(await convergence.locator('.figure-readout').textContent(), /common threshold N = 6.*entire tail/);
      await convergence.getByRole('button', { name: 'Pointwise: xⁿ' }).click();
      await convergence.locator('.figure-playback button').first().click();
      await page.waitForFunction(() => +document.querySelector('#convergence input[aria-label="Animation progress"]').value > .15);
      const movedWitness = await page.evaluate(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#convergence'));
        const p = Object.values(board.objects).find(o => o.name === 'W'); return [p.X(), p.rendNode.getAttribute('cx')];
      });
      assert.notEqual(movedWitness[0], witness[0]); assert.ok(Number.isFinite(+movedWitness[1]));
      assert.notEqual(movedWitness[1], witness[2], 'the rendered SVG witness must move as well as its mathematical coordinates');
      await convergence.locator('.figure-playback button').first().click();

      const continuity = await ready(page, 'continuity');
      // Check actual graph coordinates across centres, tolerances and both sides of the window.
      for (const a of [-.8, 0, .7, .8]) for (const epsilon of [.05, .5, .9]) for (const probe of [-.99, .99]) {
        await range(continuity, 0, a); await range(continuity, 1, epsilon); await range(continuity, 2, probe);
        const points = await page.evaluate(() => {
          const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#continuity'));
          return Object.values(board.objects).filter(o => ['A', 'P'].includes(o.name)).map(o => [o.name, o.X(), o.Y()]);
        });
        const A = points.find(p => p[0] === 'A'), P = points.find(p => p[0] === 'P');
        const delta = epsilon / (2 * Math.abs(a) + 1);
        assert.ok(Math.abs(P[1] - a) < delta); assert.ok(Math.abs(P[2] - A[2]) < epsilon);
        assert.ok(Math.abs(P[2] - P[1] ** 2) < 1e-12);
      }
      await range(continuity, 0, .7); await range(continuity, 1, .5); await range(continuity, 2, .8);
      await continuity.locator('.figure-slider input').first().focus(); await page.keyboard.press('ArrowLeft');
      assert.match(await continuity.locator('.figure-readout').textContent(), /a = 0.69/);

      const fejer = await ready(page, 'fejer');
      // Independent midpoint quadrature over the rendered functions checks normalisation and moment.
      for (const k of [1, 5, 12]) {
        await range(fejer, 0, k);
        const curves = await page.evaluate(() => {
          const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#fejer'));
          return Object.values(board.objects).filter(o => o.elType === 'curve').map(o =>
            Array.from({ length: 4001 }, (_, i) => { const t = -Math.PI + (i + .5) * 2 * Math.PI / 4001; return [t, o.Y(t)]; }));
        });
        const dt = 2 * Math.PI / 4001;
        for (const curve of curves) assert.ok(Math.abs(curve.reduce((s, p) => s + p[1], 0) * dt - 1) < 1e-9);
        assert.ok(Math.min(...curves[1].map(p => p[1])) >= -1e-12);
        const moment = curves[1].reduce((s, p) => s + Math.sin(p[0] / 2) ** 2 * p[1], 0) * dt;
        assert.ok(Math.abs(moment - 1 / (2 * (k + 1))) < 1e-10);
        const tail = curves[1].filter(p => Math.abs(p[0]) >= 1).reduce((s, p) => s + p[1], 0) * dt;
        assert.ok(tail <= 1 / (2 * (k + 1) * Math.sin(.5) ** 2));
      }
      const density = await ready(page, 'density');
      const probability = density.getByRole('button', { name: 'Use probability weights' });
      const densityStatus = density.locator('.figure-readout');
      assert.equal(await densityStatus.getAttribute('role'), 'status');
      assert.equal(await densityStatus.getAttribute('aria-live'), 'polite');
      assert.equal(await densityStatus.getAttribute('aria-atomic'), 'true');
      assert.ok(await density.evaluate(root => {
        const board = root.querySelector('.figure-board'), controls = root.querySelector('.figure-controls');
        const status = root.querySelector('[role="status"]');
        const explanation = [...root.querySelectorAll('.figure-explanation')].find(p => p !== status);
        const before = (a, b) => !!(a.compareDocumentPosition(b) & Node.DOCUMENT_POSITION_FOLLOWING);
        return before(board, controls) && before(controls, status) && before(status, explanation)
          && controls.contains(root.querySelector('button[aria-pressed]'));
      }), 'the plot is followed by controls, status and then explanatory prose');
      assert.ok(await density.locator('.figure-board svg text, .figure-board .JXGtext').evaluateAll(nodes =>
        nodes.filter(node => node.getBoundingClientRect().width > 0 && getComputedStyle(node).visibility !== 'hidden').length > 0
          && nodes.filter(node => node.getBoundingClientRect().width > 0 && getComputedStyle(node).visibility !== 'hidden').every(node => parseFloat(getComputedStyle(node).fontSize) >= 16)), 'diagram labels keep the shared readable typography');

      assert.equal(await densityStatus.evaluate(status => {
        const observer = new MutationObserver(() => {});
        observer.observe(status, { childList: true, subtree: true, characterData: true });
        const input = status.closest('.figure-stage').querySelectorAll('.figure-slider input')[3];
        input.value = '-5'; input.dispatchEvent(new Event('input', { bubbles: true }));
        const count = observer.takeRecords().length; observer.disconnect(); return count;
      }), 0, 'a zero-weight observable change does not rewrite an unchanged status');
      // Independent finite sums also check the rendered masses and signed bar heights.
      for (const a of [0, 2]) for (const weight of [0, 2, 4])
        for (const b of [-2, 0, 3]) for (const c of [-5, 5]) for (const normalise of [false, true]) {
          await range(density, 0, a); await range(density, 1, weight);
          await range(density, 2, b); await range(density, 3, c);
          const total = a / 4 + weight / 2;
          if (total > 0 && (await probability.getAttribute('aria-pressed') === 'true') !== normalise) await probability.click();
          const divisor = normalise && total > 0 ? total : 1;
          const integral = (a / 4 + weight * b / 2) / divisor;
          const displayed = await density.locator('.figure-readout').textContent();
          const weighted = normalise && total > 0 ? '∫(f/Z)g dμ' : '∫fg dμ';
          assert.ok(displayed.includes(`${weighted} = ${integral.toFixed(3)}`), 'change of measure retains the correct signed sum');
          assert.ok(displayed.includes(`displayed total mass = ${(normalise && total > 0 ? 1 : total).toFixed(3)}`));
          if (total === 0) {
            assert.ok(await probability.isDisabled());
            assert.match(displayed, /Zero measure: probability normalisation unavailable/);
            assert.ok(!/NaN|Infinity/.test(displayed));
          }
          const heights = await page.evaluate(() => {
            const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#density'));
            return Object.values(board.objects).filter(o => o.elType === 'polygon')
              .map(o => o.vertices[2].Y() - o.vertices[1].Y());
          });
          for (let atom = 0; atom < 3; atom++) {
            const original = [.25, .5, .25][atom];
            const weightedMass = [a / 4, weight / 2, 0][atom] / divisor;
            const observable = [1, b, c][atom];
            assert.ok(Math.abs(heights[3 * atom] - original) < 1e-10);
            assert.ok(Math.abs(heights[3 * atom + 1] - weightedMass) < 1e-10);
            assert.ok(Math.abs(heights[3 * atom + 2] - .35 * observable * weightedMass) < 1e-10);
          }
        }
      await range(density, 0, 2); await range(density, 1, 2);
      await range(density, 2, 3); await range(density, 3, 4);
      if (await probability.getAttribute('aria-pressed') === 'true') await probability.click();
      const massStroke = () => page.evaluate(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#density'));
        const node = Object.values(board.objects).filter(o => o.elType === 'polygon')[4].borders[1].rendNode;
        return { height: node.getBoundingClientRect().height, opacity: +getComputedStyle(node).strokeOpacity };
      });
      const before = await massStroke();
      await density.locator('.figure-playback button').first().click();
      await page.waitForFunction(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#density'));
        const p = Object.values(board.objects).filter(o => o.elType === 'polygon')[4];
        return +document.querySelector('#density input[aria-label="Animation progress"]').value > .1
          && Math.abs(p.vertices[2].Y() - p.vertices[1].Y() - 1) > .1;
      });
      await density.locator('.figure-playback button').first().click();
      const after = await massStroke();
      assert.ok(Math.abs(after.height - before.height) > 1, 'density animation must visibly resize the weighted-mass stroke');
      assert.ok(after.opacity > .5, 'the resized mass remains visible');
      for (const theme of ['light', 'dark']) {
        await page.evaluate(t => { document.documentElement.dataset.theme = t; }, theme);
        for (const name of names) await page.locator(`#${name}`).screenshot({ path: path.join(output, `${protocol}-${theme}-${name}.png`) });
      }
      await page.setViewportSize({ width: 390, height: 844 });
      assert.ok(await density.locator('.figure-board').evaluate(node => node.clientHeight >= 360));
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
      for (const name of names) await page.locator(`#${name}`).screenshot({ path: path.join(output, `${protocol}-narrow-${name}.png`) });
      await page.emulateMedia({ media: 'print' });
      for (const name of names) {
        assert.ok(await page.locator(`#${name} .figure-preview`).isVisible());
        assert.ok(!await page.locator(`#${name} .figure-stage`).isVisible());
      }
      await page.locator('#density').screenshot({ path: path.join(output, `${protocol}-print-density.png`) });
      assert.deepEqual(errors, []); await page.close();
      console.log(`${protocol}: convergence witnesses, epsilon–delta windows, Fourier masses/moments, density sums/zero measure/normalisation, keyboard, themes, narrow layout and print passed`);
    }
    const reduced = await browser.newPage({ reducedMotion: 'reduce' });
    await reduced.goto(`file://${output}/nested/index.html`);
    const stepped = await ready(reduced, 'convergence');
    await stepped.getByRole('button', { name: 'Advance animation one step', exact: true }).click();
    assert.ok(+await stepped.locator('input[aria-label="Animation progress"]').inputValue() > 0);
    await reduced.close();
    const noScript = await browser.newPage({ javaScriptEnabled: false });
    await noScript.goto(`file://${output}/nested/index.html`);
    for (const name of names) assert.ok(await noScript.locator(`#${name} .figure-preview`).isVisible());
    await noScript.setViewportSize({ width: 390, height: 844 });
    assert.ok(await noScript.locator('#density .figure-preview').evaluate(svg => {
      const scale = svg.getScreenCTM().a;
      return [...svg.querySelectorAll('text')].every(text => parseFloat(getComputedStyle(text).fontSize) * scale >= 14);
    }), 'script-free phone preview keeps readable labels instead of shrinking a wide canvas');
    await noScript.locator('#density').screenshot({ path: path.join(output, 'script-free-narrow-density.png') });
    await noScript.close();
    console.log('Reduced motion and script-free previews passed. Screenshots:', output);
  } finally {
    if (browser) await browser.close();
    await new Promise(resolve => server.close(resolve));
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
