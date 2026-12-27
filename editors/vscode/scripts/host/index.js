'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vscode = require('vscode');

/** Runs in a real extension host; no VSCode or language-server mocks. */
exports.run = async function run() {
  const passed = [];
  let document;
  const resultPath = path.join(vscode.workspace.workspaceFolders[0].uri.fsPath, '..', 'result.json');
  // A wait is bounded only to stop a hung run: no machine load delays a
  // correct one ten minutes, so reaching it means the state will never come.
  // A timeout says what the Goals view showed instead.
  let api;
  const waitFor = async (label, test) => {
    const deadline = Date.now() + 600000;
    while (Date.now() < deadline) {
      const result = await test(); if (result) return result;
      await new Promise(resolve => setTimeout(resolve, 100));
    }
    throw new Error(`Timed out: ${label}; the Goals view showed:\n${api?.proofState()}`);
  };
  try {
    const extension = vscode.extensions.getExtension('graded.graded-theories');
    assert.ok(extension); api = await extension.activate();
    const uri = vscode.Uri.joinPath(vscode.workspace.workspaceFolders[0].uri, 'Example.grd');
    document = await vscode.workspace.openTextDocument(uri);
    const source = await vscode.window.showTextDocument(document, {viewColumn: vscode.ViewColumn.One});
    const position = document.positionAt(document.getText().indexOf('Just x'));
    source.selection = new vscode.Selection(position, position);
    await vscode.commands.executeCommand('graded.showGoals');
    const proof = { getText: () => api.proofState() };
    await waitFor('kernel-checked document', () => proof.getText().startsWith('Checked'));
    assert.equal(vscode.languages.getDiagnostics(uri).filter(d => d.severity === vscode.DiagnosticSeverity.Error).length, 0);
    passed.push('server starts and checks a real theory');
    // The Goals view lives in the panel: the source keeps the only editor group and the focus.
    assert.equal(vscode.window.tabGroups.all.length, 1);
    assert.deepEqual(vscode.window.tabGroups.all[0].tabs.map(tab => tab.label), ['Example.grd']);
    assert.equal(vscode.window.activeTextEditor.document.uri.toString(), uri.toString());
    passed.push('the Goals view opens in the panel without taking an editor column or the focus');
    const definitions = await vscode.commands.executeCommand('vscode.executeDefinitionProvider', uri, position);
    assert.equal(definitions.length, 1);
    assert.equal((definitions[0].range || definitions[0].targetSelectionRange).start.line, 4);
    passed.push('constructor navigation reaches its declaration');
    const legend = await vscode.commands.executeCommand('vscode.provideDocumentSemanticTokensLegend', uri);
    const semantic = await vscode.commands.executeCommand('vscode.provideDocumentSemanticTokens', uri);
    assert.ok(legend.tokenTypes.includes('enumMember'));
    let line = 0; let character = 0; let found = false;
    for (let i = 0; i < semantic.data.length; i += 5) {
      const [dl, dc, , kind] = semantic.data.slice(i, i + 5);
      line += dl; character = dl === 0 ? character + dc : dc;
      if (line === position.line && character === position.character) {
        assert.equal(legend.tokenTypes[kind], 'enumMember'); found = true;
      }
    }
    assert.ok(found); passed.push('resolved constructor semantic highlighting');
    const folds = await vscode.commands.executeCommand('vscode.executeFoldingRangeProvider', uri);
    assert.ok(folds.some(fold => fold.start === 1 && fold.end === 9));
    assert.ok(folds.some(fold => fold.start === 5 && fold.end === 6));
    assert.ok(folds.some(fold => fold.start === 7 && fold.end === 9));
    passed.push('section, function and lemma folding');
    const cursor = document.positionAt(document.getText().indexOf('simp add:'));
    source.selection = new vscode.Selection(cursor, cursor);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('proof goals', () => proof.getText().includes('⊢'));
    // Stepping shows another observation of the same proof, and following resumes the cursor's.
    const shown = api.snapshot().observation;
    await vscode.commands.executeCommand(shown > 0 ? 'graded.previousProofState' : 'graded.nextProofState');
    await waitFor('another step', () => api.snapshot().observation !== shown);
    await vscode.commands.executeCommand('graded.followCursor');
    await waitFor('the step at the cursor', () => api.snapshot().observation === shown);
    passed.push('stepping through a proof and returning to the cursor');
    await vscode.commands.executeCommand('graded.recheck');
    await waitFor('a checked theory after asking again', () => !api.snapshot().stale && api.snapshot().state === 'checked' && proof.getText().includes('⊢'));
    passed.push('rechecking a theory on request');
    const conclusion = api.snapshot().goals[0].conclusion;
    const identity = conclusion.spans.find(span => span.entity?.name === 'Example.identity');
    assert.ok(identity, JSON.stringify(conclusion));
    assert.equal(conclusion.text.slice(identity.start, identity.end), 'identity');
    assert.equal(identity.token, 'function');
    passed.push('goals carry the declarations their names resolve to');
    // After the presumption and before the claim: on the claim's statement the view shows the goal it opens.
    const presumed = 'presume pending: ?zero = ?zero';
    const deferred = document.positionAt(document.getText().indexOf(presumed) + presumed.length);
    source.selection = new vscode.Selection(deferred, deferred);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('deferred obligations and abbreviations', () => proof.getText().includes('Deferred obligations\n  goal 2')
      && proof.getText().includes('Term abbreviations\n') && proof.getText().includes('zero = Zero'));
    passed.push('structured presumptions and term bindings reach the real Goals view');
    const alias = document.positionAt(document.getText().indexOf('?zero = ?zero') + 1);
    const completion = await vscode.commands.executeCommand('vscode.executeCompletionItemProvider', uri, alias);
    assert.ok(completion.items.some(item => item.label === 'zero'));
    const hover = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, alias);
    const hoverTexts = hover.flatMap(item => item.contents.map(content =>
      (content.value || content)));
    assert.ok(hoverTexts.some(text => text.includes('?zero = Zero')), JSON.stringify(hoverTexts));
    passed.push('term abbreviation completion and hover');
    const continuation = document.positionAt(document.getText().indexOf('rule that[of Zero]'));
    source.selection = new vscode.Selection(continuation, continuation);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('obtains continuation context', () => proof.getText().includes('that:')
      && proof.getText().includes('thesis : prop'));
    assert.ok(!proof.getText().includes('\nn : nat\n'));
    passed.push('obtains displays the continuation without an assumed witness');
    const opened = 'case (step k)';
    const induction = document.positionAt(document.getText().indexOf(opened) + opened.length);
    source.selection = new vscode.Selection(induction, induction);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('named induction branches', () => proof.getText().includes('Pending cases\n  goal 1: step')
      && proof.getText().includes('  goal 2: base') && proof.getText().includes('step.IH:'));
    const annotation = document.positionAt(document.getText().indexOf('case_names'));
    const annotationHover = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, annotation);
    assert.ok(annotationHover.length > 0);
    passed.push('named induction branches and premise roles reach the Goals view');
    const bundled = document.positionAt(document.getText().indexOf('show origin_mark'));
    source.selection = new vscode.Selection(bundled, bundled);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('proof-local bundle notation', () => proof.getText().startsWith('Checked')
      && proof.getText().includes('origin_mark'));
    const localFolds = await vscode.commands.executeCommand('vscode.executeFoldingRangeProvider', uri);
    const bundleLine = document.positionAt(document.getText().indexOf('bundle Words')).line;
    assert.ok(localFolds.some(fold => fold.start === bundleLine && fold.end === bundleLine + 2));
    passed.push('proof-local bundle notation and folding');
    const composed = document.positionAt(document.getText().indexOf('show p ∧ q'));
    source.selection = new vscode.Selection(composed, composed);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('composed locale assumptions', () => proof.getText().startsWith('Checked')
      && proof.getText().includes('Left.holds:') && proof.getText().includes('Right.holds:'));
    const inherited = document.positionAt(document.getText().indexOf('exact Left.holds') + 6);
    const inheritedHover = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, inherited);
    assert.ok(inheritedHover.length > 0);
    passed.push('composed locale assumptions and inherited fact hover');
    const localDefinition = document.positionAt(document.getText().indexOf('show successor') + 5);
    source.selection = new vscode.Selection(localDefinition, localDefinition);
    await vscode.commands.executeCommand('graded.showGoals');
    // The locale's own facts, successor.def among them, are counted rather than listed.
    await waitFor('locale definition context', () => proof.getText().startsWith('Checked')
      && /facts? of the open locale (is|are) held but not listed/.test(proof.getText()));
    const definitionHover = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, localDefinition);
    assert.ok(definitionHover.flatMap(item => item.contents.map(content =>
      (content.value || content))).some(text => text.includes('successor : nat') && text.includes('Expands to')));
    const definitionLocations = await vscode.commands.executeCommand('vscode.executeDefinitionProvider', uri, localDefinition);
    assert.equal(definitionLocations.length, 1);
    assert.equal((definitionLocations[0].range || definitionLocations[0].targetSelectionRange).start.line,
      document.positionAt(document.getText().indexOf('def successor')).line);
    passed.push('locale definitions show local types and navigate to their declaration');
    const beforeAutomation = proof.getText();
    const automation = document.positionAt(document.getText().indexOf('show successor = Suc n by (simp'));
    source.selection = new vscode.Selection(automation, automation);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('reopened locale automation', () => proof.getText() !== beforeAutomation
      && proof.getText().startsWith('Checked') && proof.getText().includes('successor'));
    passed.push('reopened locale automation checks in the real Goals view');
    const bundleUse = document.positionAt(document.getText().indexOf('Bundled.Equations') + 'Bundled.'.length);
    const bundleHover = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, bundleUse);
    const bundleText = bundleHover.flatMap(item => item.contents.map(content =>
      (content.value || content).replace(/\\/g, '')));
    assert.ok(bundleText.some(text => text.includes('Bundle Example.Bundled.Equations')
      && text.includes('Theory scope') && text.includes('[simp]')), JSON.stringify(bundleText));
    const bundleCompletion = await vscode.commands.executeCommand('vscode.executeCompletionItemProvider', uri, bundleUse);
    assert.ok(bundleCompletion.items.some(item => item.label === 'Bundled.Equations'));
    const bundleLocations = await vscode.commands.executeCommand('vscode.executeDefinitionProvider', uri, bundleUse);
    assert.equal(bundleLocations.length, 1);
    assert.equal((bundleLocations[0].range || bundleLocations[0].targetSelectionRange).start.line,
      document.positionAt(document.getText().indexOf('bundle Equations')).line);
    assert.ok(bundleText.some(text => text.includes('Notation: Example.Bundled.origin_word')
      && text.includes('Notation: Example.Bundled.following_word')), JSON.stringify(bundleText));
    const capturedUse = document.positionAt(document.getText().indexOf('bundle_following = Suc'));
    const capturedLocations = await vscode.commands.executeCommand('vscode.executeDefinitionProvider', uri, capturedUse);
    assert.equal(capturedLocations.length, 1);
    assert.equal((capturedLocations[0].range || capturedLocations[0].targetSelectionRange).start.line,
      document.positionAt(document.getText().indexOf('def following')).line);
    passed.push('captured notation retains interpreted identities and definition navigation');
    const bundledProof = document.positionAt(document.getText().indexOf('show bundle_following'));
    source.selection = new vscode.Selection(bundledProof, bundledProof);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('interpreted bundle activation', () => proof.getText().startsWith('Checked')
      && proof.getText().includes('bundle_origin'));
    passed.push('interpreted bundles provide completion, hover, source navigation and checked automation');
    const pipeline = document.positionAt(document.getText().indexOf('show r by exact'));
    source.selection = new vscode.Selection(pipeline, pipeline);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('selected fact pipeline', () => proof.getText().startsWith('Checked')
      && proof.getText().includes('rules') && proof.getText().includes('premises'));
    const transformation = document.positionAt(document.getText().indexOf('[OF premises') + 1);
    const transformationHover = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, transformation);
    assert.ok(transformationHover.length > 0);
    passed.push('selected fact pipelines check and expose transformation help');
    const scratch = document.positionAt(document.getText().indexOf('note retained'));
    source.selection = new vscode.Selection(scratch, scratch);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('notepad context', () => proof.getText().includes('Notepad context')
      && proof.getText().includes('This notepad has no goal, and its facts are not published.'));
    passed.push('notepads display checked forward context without a goal');
    const documented = document.positionAt(document.getText().indexOf('documented_identity Zero'));
    const documentedHover = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, documented);
    const documentation = documentedHover.flatMap(item => item.contents.map(content => content.value || content)).join('\n');
    assert.ok(documentation.includes('](data:image/svg+xml;base64,'), documentation);
    const link = documentation.match(/\]\(command:graded\.openEntity\?([^)]*)\)/);
    assert.ok(link, documentation);
    await vscode.commands.executeCommand('graded.openEntity', ...JSON.parse(decodeURIComponent(link[1])));
    const same = document.positionAt(document.getText().indexOf('lemma same')).line;
    await waitFor('the documented reference opens its lemma', () =>
      vscode.window.activeTextEditor?.selection.start.line === same);
    passed.push('documentation hovers typeset mathematics and open the declarations they name');
    const aliasUse = document.positionAt(document.getText().indexOf('continuation nat'));
    const aliasHovers = await vscode.commands.executeCommand('vscode.executeHoverProvider', uri, aliasUse);
    const aliasDescription = aliasHovers.flatMap(item => item.contents.map(content => content.value || content)).join('\n');
    assert.ok(aliasDescription.includes('alias Example.continuation α ='), aliasDescription);
    assert.ok(aliasDescription.includes('(nat → prop) → prop'), aliasDescription);
    const aliasDefinitions = await vscode.commands.executeCommand('vscode.executeDefinitionProvider', uri, aliasUse);
    assert.equal(aliasDefinitions.length, 1);
    assert.equal((aliasDefinitions[0].range || aliasDefinitions[0].targetSelectionRange).start.line,
      document.positionAt(document.getText().indexOf('alias continuation')).line);
    passed.push('type aliases hover with substituted expansions and navigate to their declaration');
    const aliasGoal = document.positionAt(document.getText().indexOf('by refl', document.getText().indexOf('lemma alias_reflexive')));
    source.selection = new vscode.Selection(aliasGoal, aliasGoal);
    await vscode.commands.executeCommand('graded.showGoals');
    await waitFor('printed alias types', () => api.snapshot()?.goals?.some(goal => goal.variables.some(variable =>
      variable.type.spans.some(span => span.entity?.name === 'Example.continuation'
        && span.expansion === '(nat → prop) → prop'))));
    passed.push('printed goal aliases retain their concrete expansion in the real extension host');
    const end = document.positionAt(document.getText().length);
    source.selection = new vscode.Selection(end, end);
    await vscode.commands.executeCommand('graded.insertSymbol', '∀');
    await waitFor('inserted symbol', () => document.getText().endsWith('∀'));
    await source.edit(builder => builder.delete(new vscode.Range(document.positionAt(document.getText().length - 1), document.positionAt(document.getText().length))));
    passed.push('a symbol is inserted at the cursor of the theory');
    const oldVersion = document.version;
    await source.edit(builder => builder.insert(new vscode.Position(0, 0), '// edit during checking\n'));
    assert.ok(document.version > oldVersion);
    await waitFor('updated proof version', () => api.snapshot()?.version === document.version && proof.getText().startsWith('Checked'));
    passed.push('unsaved edits recheck and update proof state');
    await vscode.commands.executeCommand('graded.restartServer');
    await waitFor('restart', () => proof.getText().startsWith('Checked'));
    passed.push('server restart recovers an unsaved buffer');
    // Checking states come from the real server and outlast the editor.
    const checking = api.checking();
    const key = uri.toString();
    await waitFor('a green gutter throughout', () => {
      const regions = checking.regions(key, document.version, document.lineCount);
      return regions.length > 1 && regions.every(region => region.state === 'checked')
        && regions[0].start === 0 && regions.at(-1).end === document.lineCount - 1;
    });
    await document.save();
    await waitFor('the theory reported checked', () => checking.theories.get(key)?.state === 'checked');
    // Another editor keeps the window from emptying, which would end the run.
    await vscode.window.showTextDocument(await vscode.workspace.openTextDocument({ content: '', language: 'plaintext' }));
    await vscode.window.tabGroups.close(vscode.window.tabGroups.all.flatMap(group => group.tabs)
      .filter(tab => tab.input?.uri?.toString() === key));
    await waitFor('closed', () => document.isClosed);
    assert.equal(checking.fileState(key), 'checked');
    document = await vscode.workspace.openTextDocument(uri);
    await vscode.window.showTextDocument(document);
    assert.ok(checking.regions(key, document.version, document.lineCount).every(region => region.state === 'checked'));
    await waitFor('rechecked after reopening', () => checking.fileState(key) === 'checked'
      && checking.regions(key, document.version, document.lineCount).length > 1);
    passed.push('gutter and explorer states persist through saving, closing and reopening');
    fs.writeFileSync(resultPath, JSON.stringify({passed}, null, 2));
  } catch (error) {
    fs.writeFileSync(resultPath, JSON.stringify({passed, error: error.stack}, null, 2));
    throw error;
  } finally {
    // The fixture belongs to the isolated test workspace. Finish the unsaved
    // buffer checks before saving it, then release the CLI's --wait marker.
    if (document && document.isDirty) await document.save();
    await vscode.commands.executeCommand('workbench.action.closeWindow');
  }
};
