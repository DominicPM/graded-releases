'use strict';
// Exhaustive finite-model checks, independently computed by transitive closure.
const { launchBrowser, temporaryDirectory } = require('./site_test_support.cjs');
const assert = require('node:assert/strict'), fs = require('node:fs'), path = require('node:path');
const root = path.resolve(__dirname, '../..'), output = temporaryDirectory('graded-reachability-closure-');
fs.cpSync(path.join(root, 'src/presentation/assets'), path.join(output, 'assets'), { recursive: true });
fs.mkdirSync(path.join(output, 'assets/diagrams/discrete'), { recursive: true });
for (const suffix of ['js', 'svg']) fs.copyFileSync(path.join(root, `src/mathematics/assets/diagrams/discrete/reachability-closure.${suffix}`), path.join(output, `assets/diagrams/discrete/reachability-closure.${suffix}`));
fs.writeFileSync(path.join(output, 'index.html'), `<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="assets/site.css"><main><figure class="diagram"><div class="interactive-figure" data-script="assets/diagrams/discrete/reachability-closure.js"><img class="figure-preview" src="assets/diagrams/discrete/reachability-closure.svg" alt="Backward reachability"><div class="figure-stage" hidden></div></div><figcaption>Backward reachability and path witnesses</figcaption></figure></main><script src="assets/site.js"></script><script src="assets/figures.js"></script>`);
const names = [...'ABCDEFGH'], edges = [[0,2],[1,3],[2,4],[2,3],[3,5],[4,6],[5,6]];
const reachable = names.map((_, i) => names.map((_, j) => i === j || edges.some(([a,b]) => a === i && b === j)));
for (let k=0;k<8;k++) for (let i=0;i<8;i++) for (let j=0;j<8;j++) reachable[i][j] ||= reachable[i][k] && reachable[k][j];
const range = (locator, value) => locator.evaluate((input, value) => { input.value=value; input.dispatchEvent(new Event('input', {bubbles:true})); }, value);
(async () => {
 const browser=await launchBrowser();
 try {
  const page=await browser.newPage({viewport:{width:1100,height:1200}}), errors=[];
  page.on('pageerror', e=>errors.push(e.message));
  await page.goto('file://'+output+'/index.html'); await page.waitForSelector('.figure-ready');
  assert.deepEqual(await page.locator('.figure-stage').evaluate(stage=>Array.from(stage.children).slice(0,4).map(node=>node.tagName==='svg'?'svg':node.classList.contains('figure-controls')?'controls':node.classList.contains('figure-readout')?'readout':'other')),['svg','controls','readout','readout']);
  const sliders=page.locator('.figure-slider input'), readouts=page.locator('.figure-readout');
  const click=name=>page.locator(`[data-action="${name}"]`).click();
  await click('step'); assert.match(await readouts.first().textContent(), /Layer 1: \{E, F, G\}/);
  await click('step'); assert.match(await readouts.first().textContent(), /Layer 2: \{C, D, E, F, G\}/);
  await page.locator('[data-action="step"]').focus(); await page.keyboard.press('Enter');
  assert.match(await readouts.first().textContent(), /Layer 3: \{A, B, C, D, E, F, G\}/);
  for(let target=0;target<8;target++) {
   await range(sliders.nth(0),target); await click('close');
   const expected=names.filter((_,i)=>reachable[i][target]);
   assert.ok((await readouts.first().textContent()).includes(`{${expected.join(', ')}}`));
   for(let inspected=0;inspected<8;inspected++) {
    await range(sliders.nth(1),inspected); const text=await readouts.nth(1).textContent();
    assert.equal(text.includes('witnesses membership'),reachable[inspected][target],text);
    if(inspected===target) assert.match(text,/zero-step path/);
    const witness=text.match(/Inspect [A-H]: ([A-H](?: → [A-H])+) witnesses/);
    if(witness) { const nodes=witness[1].split(' → ').map(n=>names.indexOf(n)); assert.equal(nodes[0],inspected); assert.equal(nodes.at(-1),target); for(let i=1;i<nodes.length;i++) assert.ok(edges.some(([a,b])=>a===nodes[i-1]&&b===nodes[i])); }
   }
   await click('twice'); assert.match(await readouts.first().textContent(),/C\(C\(Q\)\) = C\(Q\)/);
   await click('reset'); assert.match(await readouts.first().textContent(),new RegExp(`Layer 0: \\{${names[target]}\\}`));
  }
  await range(sliders.nth(0),6); await range(sliders.nth(1),0); await click('step');
  for(const theme of ['light','dark']) {
   await page.evaluate(theme=>document.documentElement.dataset.theme=theme,theme);
   await page.screenshot({path:path.join(output,`${theme}.png`),fullPage:true});
  }
  await page.setViewportSize({width:390,height:844}); await page.waitForFunction(()=>document.documentElement.scrollWidth<=innerWidth);
  assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false);
  assert.equal(await readouts.first().getAttribute('aria-live'),'polite');
  await page.screenshot({path:path.join(output,'mobile.png'),fullPage:true});
  assert.deepEqual(errors,[]); console.log(`Reachability closure passed in Chromium; screenshots: ${output}`);
 } finally { await browser.close(); }
})().catch(error=>{console.error(error);process.exitCode=1;});
