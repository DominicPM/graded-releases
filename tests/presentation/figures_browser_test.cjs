'use strict';

const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const http = require('node:http');
const repo = path.resolve(__dirname, '../..');
const output = temporaryDirectory('graded-figure-browser-');
fs.cpSync(path.join(repo, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.cpSync(path.join(repo, 'src/mathematics/assets/diagrams'), path.join(output, 'assets/diagrams'), { recursive: true });
const figure = (name, id) => {
  const previewName = ['analysis/missing', 'analysis/broken', 'analysis/discrete'].includes(name) ? 'analysis/wirtinger' : name;
  const svg = fs.readFileSync(path.join(output, `assets/diagrams/${previewName}.svg`), 'utf8')
    .replace('<svg ', `<svg class="figure-preview" aria-label="${name}" aria-describedby="${id}-description" `)
    .replace(/<desc(?:\s[^>]*)?>/, `<desc id="${id}-description">`);
  return `<figure class="diagram"><div id="${id}" class="interactive-figure" data-script="assets/diagrams/${name}.js">${svg}<div class="figure-stage" hidden></div></div><figcaption>${name}</figcaption></figure>`;
};
const html = `<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><base href="../"><link rel="stylesheet" href="assets/site.css"></head><body><main>
${figure('geometry/nine-point', 'geometry')}${figure('analysis/derivative', 'derivative')}${figure('analysis/wirtinger', 'energy')}${figure('analysis/derivative', 'duplicate')}${figure('analysis/discrete', 'discrete')}
<details><summary>Another view</summary>${figure('analysis/wirtinger', 'collapsed')}</details>
${figure('analysis/missing', 'missing')}${figure('analysis/broken', 'broken')}
<figure class="diagram"><div id="wide-diagram" class="diagram-viewport" role="region" aria-label="A wide diagram" tabindex="0"><svg class="tikz wide" width="1400" height="100" style="min-width: 933px" viewBox="0 0 700 50"><a id="diagram-child-link" href="#wide-diagram" tabindex="0"><text x="5" y="25">Readable diagram text</text></a></svg></div><figcaption>A wide static diagram</figcaption></figure>
</main><script src="assets/site.js"></script><script src="assets/figures.js"></script></body></html>`;
fs.mkdirSync(path.join(output, 'nested'));
fs.writeFileSync(path.join(output, 'nested/index.html'), html);
fs.writeFileSync(path.join(output, 'assets/diagrams/analysis/broken.js'), 'GradedDiagrams.define(document.currentScript,{libraries:[],mount(){throw Error("intentional mount failure")}});');
fs.writeFileSync(path.join(output, 'assets/diagrams/analysis/discrete.js'), `GradedDiagrams.define(document.currentScript, {
  libraries: ['anime'], mount(ctx) {
    const state = { value: 0 }, output = ctx.text('Discrete state: 0');
    const timeline = ctx.anime.createTimeline({ autoplay: false, defaults: { ease: 'linear' },
      onRender() { output.textContent = 'Discrete state: ' + Math.floor(state.value); } });
    timeline.add(state, { value: [0, 5], duration: 1000 });
    ctx.playback(timeline, { steps: 5 });
    return { dispose() {} };
  }
});`);
fs.copyFileSync(path.join(output, 'assets/diagrams/analysis/wirtinger.svg'), path.join(output, 'assets/diagrams/analysis/broken.svg'));
fs.copyFileSync(path.join(output, 'assets/diagrams/analysis/wirtinger.svg'), path.join(output, 'assets/diagrams/analysis/missing.svg'));
const mime = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css; charset=utf-8', '.svg': 'image/svg+xml', '.woff2': 'font/woff2' };
const server = http.createServer((req, res) => {
  const file = path.join(output, decodeURIComponent(req.url.split('?')[0]));
  if (!file.startsWith(output + path.sep) || !fs.existsSync(file) || fs.statSync(file).isDirectory()) { res.writeHead(404).end(); return; }
  res.setHeader('Content-Type', mime[path.extname(file)] || 'application/octet-stream');
  res.end(fs.readFileSync(file));
});
const range = async (locator, value) => locator.evaluate((input, n) => { input.value = String(n); input.dispatchEvent(new Event('input', { bubbles: true })); }, value);
const transitionsFinished = element => element.evaluate(node => Promise.all(node.getAnimations().map(animation => animation.finished.catch(() => {}))));
const assertButtonContrast = async button => {
  const colours = await button.evaluate(element => {
    const style = getComputedStyle(element), canvas = document.createElement('canvas');
    canvas.width = canvas.height = 1;
    const ctx = canvas.getContext('2d');
    const rgb = colour => {
      ctx.clearRect(0, 0, 1, 1); ctx.fillStyle = colour; ctx.fillRect(0, 0, 1, 1);
      return [...ctx.getImageData(0, 0, 1, 1).data].slice(0, 3);
    };
    return { appearance: style.appearance, text: rgb(style.color), background: rgb(style.backgroundColor) };
  });
  const luminance = rgb => rgb.map(value => value / 255).map(value => value <= .04045 ? value / 12.92 : ((value + .055) / 1.055) ** 2.4)
    .reduce((sum, value, index) => sum + value * [.2126, .7152, .0722][index], 0);
  const a = luminance(colours.text), b = luminance(colours.background);
  assert.equal(colours.appearance, 'none', 'native hover painting must not override the themed button surface');
  assert.ok((Math.max(a, b) + .05) / (Math.min(a, b) + .05) >= 4.5, `button contrast: ${JSON.stringify(colours)}`);
};
(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const browser = await launchBrowser();
  try {
    for (const base of [`file://${output}`, `http://127.0.0.1:${server.address().port}`]) {
      const page = await browser.newPage({ viewport: { width: 1100, height: 900 } });
      const errors = []; page.on('pageerror', error => errors.push(error.message));
      await page.goto(`${base}/nested/index.html`);
      console.log('Testing', page.url());
      for (const id of ['geometry', 'derivative', 'energy', 'duplicate', 'discrete', 'missing', 'broken']) {
        await page.locator(`#${id}`).scrollIntoViewIfNeeded();
        await page.waitForFunction(id => /figure-(ready|failed)/.test(document.getElementById(id).className), id);
      }
      assert.equal(await page.locator('#collapsed.figure-ready').count(), 0);
      await page.locator('summary').click();
      await page.locator('#collapsed').scrollIntoViewIfNeeded();
      await page.waitForSelector('#collapsed.figure-ready');
      assert.equal(await page.locator('.figure-ready').count(), 6);
      assert.equal(await page.locator('#geometry .figure-board').getAttribute('aria-describedby'), 'geometry-description',
        'interactive boards retain the authored preview description');
      assert.equal(await page.locator('.figure-failed').count(), 2);
      assert.equal(await page.locator('#missing .figure-preview').isVisible(), true);
      assert.equal(await page.locator('#broken .figure-preview').isVisible(), true);
      assert.equal(await page.locator('script[src="assets/anime/anime.umd.min.js"]').count(), 1);
      assert.equal(await page.locator('script[src="assets/jsxgraph/jsxgraphcore.js"]').count(), 1);
      assert.equal(await page.locator('script[src="assets/diagrams/analysis/derivative.js"]').count(), 1);
      // Playing a figure then scrolling it away must pause it.
      await page.locator('#geometry').scrollIntoViewIfNeeded();
      await page.locator('#geometry .figure-playback button').first().click();
      await page.waitForFunction(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#geometry'));
        return Object.values(board.objects).filter(p => p.elType === 'point' && p.name === ''
          && p.getAttribute('size') === 3 && getComputedStyle(p.rendNode).display !== 'none').length >= 6;
      });
      const movingMarker = () => page.evaluate(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#geometry'));
        const marker = Object.values(board.objects).find(p => p.elType === 'point' && p.name === ''
          && p.visProp.fillcolor === 'var(--figure-green)' && p.getAttribute('size') === 3);
        return { x: Number(marker.rendNode.getAttribute('cx')), y: Number(marker.rendNode.getAttribute('cy')),
          opacity: Number(getComputedStyle(marker.rendNode).fillOpacity),
          targetOpacity: Number(marker.rendNode.getAttribute('fill-opacity')) };
      });
      await page.waitForFunction(() => Number(document.querySelector('#geometry input[aria-label="Animation progress"]').value) >= .15);
      const firstMarker = await movingMarker();
      await page.waitForFunction(first => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#geometry'));
        const marker = Object.values(board.objects).find(p => p.elType === 'point' && p.name === ''
          && p.visProp.fillcolor === 'var(--figure-green)' && p.getAttribute('size') === 3);
        return Math.hypot(Number(marker.rendNode.getAttribute('cx')) - first.x, Number(marker.rendNode.getAttribute('cy')) - first.y) > 2;
      }, firstMarker);
      const nextMarker = await movingMarker();
      assert.ok(Math.hypot(nextMarker.x - firstMarker.x, nextMarker.y - firstMarker.y) > 2,
        'Play changes the rendered SVG marker coordinates');
      assert.ok(nextMarker.opacity > .2 && Math.abs(nextMarker.opacity - nextMarker.targetOpacity) < .05,
        'moving markers remain visible: WebKit must not restart JSXGraph CSS opacity transitions each frame');
      assert.ok(Number(await page.locator('#geometry input[aria-label="Animation progress"]').inputValue()) > 0,
        'actual playback advances the construction');
      await page.locator('#derivative').scrollIntoViewIfNeeded();
      await page.waitForFunction(() => document.querySelector('#geometry .figure-playback button').getAttribute('aria-pressed') === 'false');
      const stopped = await page.locator('#geometry input[aria-label="Animation progress"]').inputValue();
      await page.waitForTimeout(100);
      assert.equal(await page.locator('#geometry input[aria-label="Animation progress"]').inputValue(), stopped);
      // Seeking must recompute state, including the exact limiting value.
      await page.locator('#derivative').scrollIntoViewIfNeeded();
      await range(page.locator('#derivative input[aria-label="Animation progress"]'), 1);
      await assert.doesNotReject(() => page.waitForFunction(() => document.querySelector('#derivative .figure-explanation').textContent.includes('h = 0.000')));
      assert.match(await page.locator('#derivative .figure-explanation').first().textContent(), /tangent slope = 1.400; remainder h² = 0.0000/);
      assert.match(await page.locator('#duplicate .figure-explanation').first().textContent(), /h = 1.500/);
      await range(page.locator('#energy input[aria-label="Animation progress"]'), 1);
      assert.match(await page.locator('#energy .figure-explanation').nth(1).textContent(), /Equality: only the first harmonic remains/);
      // An independent quadrature checks the displayed finite-family energies.
      await range(page.locator('#energy .figure-slider input').nth(0), .3);
      await range(page.locator('#energy .figure-slider input').nth(1), -.4);
      await range(page.locator('#energy .figure-slider input').nth(2), .6);
      let mass = 0, energy = 0; const count = 20000, dt = 2 * Math.PI / count;
      for (let i = 0; i < count; i++) {
        const t = -Math.PI + (i + .5) * dt;
        mass += (.3 * Math.cos(t) - .4 * Math.sin(t) + .6 * Math.cos(2 * t)) ** 2 * dt;
        energy += (-.3 * Math.sin(t) - .4 * Math.cos(t) - 1.2 * Math.sin(2 * t)) ** 2 * dt;
      }
      const display = await page.locator('#energy .figure-explanation').nth(1).textContent();
      assert.ok(display.includes(mass.toFixed(4)) && display.includes(energy.toFixed(4)), display);
      await page.locator('#geometry').scrollIntoViewIfNeeded();
      const visibleConstructionPoints = () => page.evaluate(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#geometry'));
        return Object.values(board.objects).filter(p => p.elType === 'point' && p.name === ''
          && p.getAttribute('size') === 3 && getComputedStyle(p.rendNode).visibility !== 'hidden'
          && getComputedStyle(p.rendNode).display !== 'none').length;
      });
      await range(page.locator('#geometry input[aria-label="Animation progress"]'), 0);
      const initialPoints = await visibleConstructionPoints();
      assert.equal(initialPoints, 3, 'initially only the side midpoints are rendered');
      await range(page.locator('#geometry input[aria-label="Animation progress"]'), .2);
      const projectedHalfway = await page.evaluate(() => {
        const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#geometry'));
        const a = board.select('A'), b = board.select('B'), c = board.select('C');
        const dx = c.X() - b.X(), dy = c.Y() - b.Y();
        const t = ((a.X() - b.X()) * dx + (a.Y() - b.Y()) * dy) / (dx * dx + dy * dy);
        const x = (a.X() + b.X() + t * dx) / 2, y = (a.Y() + b.Y() + t * dy) / 2;
        return Object.values(board.objects).some(p => p.elType === 'point'
          && p.visProp.fillcolor === 'var(--figure-green)' && Math.hypot(p.X() - x, p.Y() - y) < 1e-8);
      });
      assert.ok(projectedHalfway, 'a green construction marker actually moves along its altitude');
      await range(page.locator('#geometry input[aria-label="Animation progress"]'), .4);
      assert.equal(await visibleConstructionPoints(), 6, 'the altitude feet visibly appear');
      await range(page.locator('#geometry input[aria-label="Animation progress"]'), 1);
      assert.equal(await visibleConstructionPoints(), 9, 'all nine points visibly appear at the end');
      for (const [cx, cy] of [[.8, 2.6], [0, 3], [4.6, .2], [6, 1.5]]) {
        await range(page.locator('#geometry .figure-slider input').nth(4), cx);
        await range(page.locator('#geometry .figure-slider input').nth(5), cy);
        const incidence = await page.evaluate(() => {
          const board = Object.values(JXG.boards).find(b => b.containerObj.closest('#geometry'));
          const circle = Object.values(board.objects).find(o => o.elType === 'circle');
          const points = Object.values(board.objects).filter(o => o.elType === 'point' && o.name === '' && o.visProp.visible !== false);
          return points.map(p => Math.abs(Math.hypot(p.X() - circle.center.X(), p.Y() - circle.center.Y()) - circle.Radius()));
        });
        assert.ok(incidence.length >= 9 && incidence.every(error => error < 1e-8), String(incidence));
      }
      await range(page.locator('#geometry .figure-slider input').nth(4), .8);
      await range(page.locator('#geometry .figure-slider input').nth(5), 0);
      assert.match(await page.locator('#geometry .figure-explanation').first().textContent(), /collinear/);
      await range(page.locator('#geometry .figure-slider input').nth(5), 2.6);
      await page.emulateMedia({ reducedMotion: 'reduce' });
      await page.waitForFunction(() => document.querySelector('#geometry .figure-playback button').textContent === 'Step');
      await page.locator('#discrete').scrollIntoViewIfNeeded();
      assert.equal(await page.locator('#discrete .figure-explanation').textContent(), 'Discrete state: 0');
      await page.locator('#discrete .figure-play').click();
      assert.equal(await page.locator('#discrete .figure-explanation').textContent(), 'Discrete state: 1',
        'the first reduced-motion Step advances one complete discrete state');
      await page.locator('#geometry').scrollIntoViewIfNeeded();
      await page.locator('#geometry .figure-playback button').first().click();
      const stepped = await page.locator('#geometry input[aria-label="Animation progress"]').inputValue();
      await page.waitForTimeout(100);
      assert.equal(await page.locator('#geometry input[aria-label="Animation progress"]').inputValue(), stepped, 'reduced motion does not start continuous playback');
      for (const theme of ['light', 'dark']) {
        await page.evaluate(theme => { document.documentElement.dataset.theme = theme; }, theme);
        await page.evaluate(() => document.fonts.ready);
        const style = await page.evaluate(() => {
          const stage = document.querySelector('#geometry .figure-stage');
          const sample = document.createElement('span'); sample.style.background = 'var(--card)'; document.body.append(sample);
          const expectedBackground = getComputedStyle(sample).backgroundColor; sample.remove();
          return { background: getComputedStyle(stage).backgroundColor, expectedBackground,
            ink: getComputedStyle(document.body).color,
            label: getComputedStyle(stage.querySelector('svg text, .JXGtext')).fill,
            font: getComputedStyle(stage.querySelector('svg text, .JXGtext')).fontFamily,
            radius: parseFloat(getComputedStyle(stage.querySelector('button')).borderRadius),
            preview: getComputedStyle(document.querySelector('#missing .figure-preview g')).fill };
        });
        assert.equal(style.background, style.expectedBackground, `${theme} plot surface follows card token`);
        assert.equal(style.label, style.ink, `${theme} plot labels follow ink token`);
        assert.equal(style.preview, style.ink, `${theme} static previews follow ink token`);
        assert.ok(style.font.includes('Source Serif 4'));
        assert.ok(style.radius > 20, 'controls use the site pill shape');
        const play = page.locator('#geometry .figure-play');
        await page.mouse.move(0, 0); await assertButtonContrast(play);
        await play.hover(); await transitionsFinished(play); await assertButtonContrast(play);
        await page.mouse.move(0, 0); await play.focus(); await transitionsFinished(play); await assertButtonContrast(play);
      }
      await page.screenshot({ path: path.join(output, base.startsWith('file:') ? 'dark-file.png' : 'dark-http.png'), fullPage: true });
      await page.setViewportSize({ width: 375, height: 760 });
      const wideDiagram = page.locator('#wide-diagram');
      await wideDiagram.scrollIntoViewIfNeeded();
      await wideDiagram.focus(); await page.keyboard.press('ArrowRight');
      await page.waitForFunction(node => node.scrollLeft > 0, await wideDiagram.elementHandle());
      assert.ok(await wideDiagram.evaluate(node => node.scrollLeft) > 0,
        'wide static diagrams support horizontal keyboard scrolling without shrinking their labels');
      assert.equal(await wideDiagram.locator('svg').evaluate(node => node.getBoundingClientRect().width), 933);
      const childLink = page.locator('#diagram-child-link');
      await childLink.evaluate(node => node.addEventListener('keydown', event => {
        if (event.key === 'ArrowRight') { event.preventDefault(); window.diagramChildKeys = (window.diagramChildKeys || 0) + 1; }
      }));
      await childLink.focus();
      const beforeChildKey = await wideDiagram.evaluate(node => node.scrollLeft);
      await page.keyboard.press('ArrowRight');
      assert.equal(await page.evaluate(() => window.diagramChildKeys), 1, 'descendants retain their own keyboard interaction');
      assert.equal(await wideDiagram.evaluate(node => node.scrollLeft), beforeChildKey,
        'region scrolling handles keys only when the region itself has focus');
      await page.screenshot({ path: path.join(output, 'narrow.png'), fullPage: true });
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth > innerWidth);
      assert.equal(overflow, false, 'no horizontal overflow');
      await page.emulateMedia({ media: 'print' });
      assert.equal(await page.locator('#geometry .figure-stage').isVisible(), false);
      assert.equal(await page.locator('#geometry .figure-preview').isVisible(), true);
      assert.ok(await wideDiagram.evaluate(node => node.querySelector('svg').getBoundingClientRect().width <= node.getBoundingClientRect().width + 1),
        'printing fits wide diagrams to the page');
      await page.emulateMedia({ media: 'screen' });
      // Removing a mounted figure releases its JSXGraph board.
      await page.locator('#duplicate').evaluate(node => node.remove());
      await page.waitForFunction(() => Object.keys(JXG.boards).length === 4);
      assert.deepEqual(errors, []);
      await page.close();
      const staticPage = await browser.newPage({ javaScriptEnabled: false });
      await staticPage.goto(`${base}/nested/index.html`);
      assert.equal(await staticPage.locator('#geometry .figure-preview').isVisible(), true);
      assert.equal(await staticPage.locator('#geometry .figure-stage').isVisible(), false);
      await staticPage.close();
      const touch = await browser.newPage({ viewport: { width: 390, height: 844 }, isMobile: true, hasTouch: true });
      await touch.goto(`${base}/nested/index.html`);
      await touch.waitForSelector('#geometry.figure-ready');
      for (const theme of ['light', 'dark']) {
        await touch.evaluate(theme => { document.documentElement.dataset.theme = theme; }, theme);
        const play = touch.locator('#geometry .figure-play');
        await play.tap(); await transitionsFinished(play); await assertButtonContrast(play);
      }
      await touch.close();
      console.log(`${base.startsWith('file:') ? 'file://' : 'HTTP'}: figures, math, independent instances, failures, reduced motion, theme, narrow layout, print, cleanup and static fallback passed`);
    }
    console.log(`Browser artifacts: ${output}`);
  } finally { await browser.close(); server.close(); }
})().catch(error => { console.error(error); server.close(); process.exitCode = 1; });
