/* The Goals view: a one-line header with the state of the proof, its step and
   the view's tools; the steps of the proof as a strip to move along; the
   focused goal as a sequent card, its judgement first and every fact once;
   the other goals by their judgements, beside it when the view is wide;
   pinned states as tabs; and what the last step changed marked. From the
   keyboard the toolbar, the strip, and the rows are one tab stop each: ← and
   → move along the first two; ↑ and ↓ move along the rows (the judgement, the
   facts and the summaries of the folds), Enter inserting a fact's name and →
   and ← opening and closing a fold (→ on an open fold visits its names); the tabs of pinned states are another,
   moved along by ← and →. */
'use strict';
const { messages, states, send, element, button, cite, insert, term, colours } = graded;
/** Tell a screen reader the summary of what is shown, only when it differs from what it was last told. */
const announce = text => graded.announce(document.getElementById('announcement'), text);
let state;
let rendered;
let delayed;
let selectedPin;
let noticed;
let proof;
/** Which folds are open: the context's by kind, kept from proof to proof, and the other goals' by number, kept within one proof. */
const opened = new Map();
const { available } = window.gradedProofState;
const phases = { before: 'before the step', after: 'after the step', failed: 'the step failed', finalised: 'kernel-checked' };

/** The least world, which every proof is held to unless it asks for more: a fact recorded there needs no mark. */
const intuitionistic = 'I';

/** A small label following a name or a proposition: a role, a grade or novelty. */
function chip(text, className, title) {
  const node = element('span', text, `chip ${className}`);
  if (title) node.title = title;
  return node;
}

const roles = { this: 'the current fact', chained: 'chained into the next step' };

/** A goal's allowance as graded judgements write it: φ @ ℓ, the world its proof may use. */
function allowance(world) {
  const node = element('span', undefined, 'allowance');
  node.append(element('span', '@', 'at'), ' ', element('span', world, 'world'));
  node.title = `Grade allowance: a proof of this goal may use the principles of world ${world}`;
  return node;
}

/** A goal's judgement: ⊢, its conclusion, and its allowance after it, the conclusion's lines hanging from the turnstile. */
function judgement(goal) {
  const line = element('span', undefined, 'judgement');
  const conclusion = element('span', undefined, 'prop');
  conclusion.append(term(goal.conclusion), ' ', allowance(goal.grade));
  if (goal.fresh) conclusion.append(chip('new', 'new', 'Not shown before the last step'));
  line.append(element('span', '⊢', 'turnstile'), conclusion);
  return line;
}


/** Variables: one quiet line that wraps, each group as x y : τ. */
function variablesView(groups) {
  const line = element('div', undefined, 'vars');
  for (const group of groups) {
    const item = element('span', undefined, `var${group.fresh ? ' fresh' : ''}`);
    if (group.fresh) item.title = 'Not shown before the last step';
    group.names.forEach((name, index) => {
      if (index) item.append(' ');
      const binder = element('span', name, 'tok tok-variable binder');
      binder.dataset.type = group.type.text;
      item.append(binder);
    });
    item.append(element('span', ' : ', 'colon'), term(group.type));
    line.append(item);
  }
  return line;
}

/** A row the arrow keys move to, out of the tab order until they do. */
function row(tag, className) {
  const line = element(tag, undefined, `${className} row`);
  line.tabIndex = -1;
  return line;
}

/** A fact in a goal: its name, then its proposition followed by its roles, grade and novelty. Enter inserts its name. */
function factRow(fact, interactive) {
  const line = row('li', `fact${fact.fresh ? ' fresh' : ''}`);
  const name = element('span', fact.name || '', `name${fact.name?.startsWith('‹') ? ' unnamed' : ''}`);
  if (fact.name) name.title = fact.name;
  const proposition = element('span', undefined, 'prop');
  proposition.append(term(fact.proposition));
  const said = [];
  for (const mark of fact.marks) { proposition.append(chip(mark, 'mark', roles[mark])); said.push(roles[mark] || mark); }
  if (fact.grade && fact.grade.label !== intuitionistic) {
    proposition.append(chip(fact.grade.label, 'grade', `Proved at grade ${fact.grade.label}: citing it needs world ${fact.grade.label}`));
    said.push(`grade ${fact.grade.label}`);
  }
  if (fact.fresh) { proposition.append(chip('new', 'new', 'Not shown before the last step')); said.push('new'); }
  line.append(name, proposition);
  line.setAttribute('aria-label', `${fact.name ? `${fact.name}: ` : ''}${fact.proposition.text}${said.length ? `; ${said.join(', ')}` : ''}`);
  if (interactive && fact.name && !fact.name.startsWith('‹') && fact.name !== 'this') {
    line.dataset.name = fact.name;
    line.setAttribute('aria-keyshortcuts', 'Enter');
    line.append(insert(fact.name));
  }
  return line;
}

function factsView(facts, interactive, label = 'Facts') {
  const list = element('ul', undefined, 'facts');
  list.setAttribute('aria-label', label);
  for (const fact of facts) list.append(factRow(fact, interactive));
  return list;
}

/** The focused goal as a sequent: the judgement it must prove first, as the target, then its variables and facts. */
function focusedView(goal, model, interactive) {
  const title = model.goals.length > 1 ? `Goal 1 of ${model.goals.length}` : 'Goal';
  const box = element('section', undefined, 'goal scope focused');
  box.setAttribute('aria-label', title);
  const head = element('div', undefined, 'goal-head');
  head.append(element('span', title, 'heading'));
  if (goal.changed) head.append(chip(`${goal.changed} changed`, 'new', 'What the last step changed is marked new'));
  const target = row('div', 'target');
  target.setAttribute('aria-label', `Prove ${goal.conclusion.text} at grade ${goal.grade}`);
  target.append(judgement(goal));
  box.append(head, target);
  if (goal.variables.length) box.append(variablesView(goal.variables));
  if (goal.facts.length) box.append(factsView(goal.facts, interactive, 'Facts of this goal'));
  if (goal.localeNote) box.append(element('p', goal.localeNote, 'locale'));
  return box;
}

/** A fold whose summary is one of the rows: Enter or Space toggles it, → opens it and ← closes it. */
function fold(key, className, label) {
  const box = element('details', undefined, className);
  box.open = opened.get(key) ?? false;
  box.addEventListener('toggle', () => { opened.set(key, box.open); rove(); });
  const summary = row('summary', 'fold');
  summary.setAttribute('aria-label', label);
  summary.append(element('span', undefined, 'chevron'));
  box.append(summary);
  return [box, summary];
}

/** Another goal: its judgement on one line, opened for its variables and facts. */
function otherView(goal, interactive) {
  const [box, summary] = fold(`goal:${goal.index}`, 'goal other scope', `Goal ${goal.index + 1}: ${goal.conclusion.text} at grade ${goal.grade}`);
  summary.append(element('span', `${goal.index + 1}`, 'index'), judgement(goal));
  const body = element('div', undefined, 'goal-body');
  if (goal.variables.length) body.append(variablesView(goal.variables));
  if (goal.facts.length) body.append(factsView(goal.facts, interactive, `Facts of goal ${goal.index + 1}`));
  if (!goal.variables.length && !goal.facts.length) body.append(element('p', 'No variables or facts of its own.', 'quiet'));
  box.append(body);
  return box;
}

/** A disclosure of context beyond the facts, folded to its summary. */
function disclosure(key, summaryText, items) {
  const [box, summary] = fold(key, 'disclosure', summaryText);
  summary.append(element('span', summaryText));
  const body = element('div', undefined, 'disclosure-body');
  for (const item of items) body.append(item);
  box.append(body);
  return box;
}

function contextView(model, interactive) {
  const fragment = document.createDocumentFragment();
  const line = (label, content) => {
    const fact = row('li', 'fact');
    const value = element('span', undefined, 'prop');
    value.append(content);
    fact.append(element('span', label, 'name'), value);
    return fact;
  };
  const labels = state.labels;
  const count = (number, noun) => `${number} ${noun}${number === 1 ? '' : 's'}`;
  if (model.calculation) {
    const steps = model.calculation.steps.map((theorem, index) => {
      const step = line(`${index + 1}`, term(theorem.proposition));
      step.classList.add('step');
      return step;
    });
    const kind = model.calculation.kind === 'collection' ? labels.collection : labels.relation;
    fragment.append(disclosure('calculation', `${kind} · ${count(steps.length, 'step')}`, [wrapFacts(steps)]));
  }
  if (model.cases.length) {
    fragment.append(disclosure('cases', `${labels.cases} · ${model.cases.map(({ name }) => name).join(', ')}`,
      [wrapFacts(model.cases.map(({ goal, name }) => line(`goal ${goal}`, element('span', name))))]));
  }
  if (model.deferred.length) {
    fragment.append(disclosure('deferred', `${labels.deferredGoals} · ${model.deferred.map(index => `goal ${index}`).join(', ')}`,
      [wrapFacts(model.deferred.map(index => line(`goal ${index}`, element('span', 'still to be proved', 'quiet'))))]));
  }
  const scope = [];
  if (model.scope.parameters.length) scope.push(line('parameters', variablesView(model.scope.parameters)));
  for (const binding of model.scope.abbreviations) scope.push(line(binding.name, term(binding.term)));
  if (model.scope.claim) scope.push(line('claim', term(model.scope.claim)));
  if (scope.length) {
    const parts = [];
    if (model.scope.parameters.length) parts.push(count(model.scope.parameters.flatMap(group => group.names).length, 'parameter'));
    if (model.scope.abbreviations.length) parts.push(count(model.scope.abbreviations.length, 'abbreviation'));
    if (model.scope.claim) parts.push('enclosing claim');
    fragment.append(disclosure('scope', `Scope · ${parts.join(', ')}`, [wrapFacts(scope)]));
  }
  return fragment;
}

function wrapFacts(lines) {
  const facts = element('ul', undefined, 'facts');
  for (const line of lines) facts.append(line);
  return facts;
}

/** The goals of a snapshot as its presentation gives them. */
function goalsView(reply, model, interactive) {
  const fragment = document.createDocumentFragment();
  if (reply.diagnostic && !state.message) fragment.append(failureView(reply, interactive));
  if (!model.goals.length) {
    if (reply.phase === 'finalised') fragment.append(doneView(reply));
    else if ([states.pending, states.checking, states.paused].includes(reply.state) && !model.facts.length) fragment.append(waitingView(reply));
    else if (model.notepad || !reply.diagnostic) {
      fragment.append(element('p', model.notepad ? 'This notepad has no goal, and its facts are not published.'
        : reply.phase ? 'No open goals at this step.' : reply.message ? '' : 'No proof state is available here.', 'empty'));
    }
    if (model.facts.length || model.localeNote) {
      const box = element('section', undefined, 'goal scope focused');
      box.append(element('div', 'Facts', 'heading'));
      if (model.facts.length) box.append(factsView(model.facts, interactive));
      if (model.localeNote) box.append(element('p', model.localeNote, 'quiet'));
      fragment.append(box);
    }
    if (model.notepad) fragment.append(contextView(model, interactive));
    return fragment;
  }
  // Side by side when the view is wide: the focused goal, and beside it the rest.
  const layout = element('div', undefined, 'layout');
  const aside = element('div', undefined, 'aside');
  if (model.goals.length > 1) {
    const others = element('div', undefined, 'others');
    others.setAttribute('aria-label', 'Other goals');
    others.setAttribute('role', 'group');
    for (const goal of model.goals.slice(1)) others.append(otherView(goal, interactive));
    aside.append(others);
  }
  aside.append(contextView(model, interactive));
  layout.append(focusedView(model.goals[0], model, interactive));
  if (aside.children.length) layout.append(aside);
  fragment.append(layout);
  return fragment;
}

/** The judgement a finished proof records: no goals, and the grade its proof needed. */
function doneView(reply) {
  const box = element('section', undefined, 'outcome done');
  const head = element('div', undefined, 'outcome-head');
  head.append(element('span', '✓', 'outcome-mark'), element('span', 'No goals', 'outcome-title'));
  box.append(head);
  if (reply.theoremGrade) {
    const line = element('p', 'The theorem is proved ', 'outcome-detail');
    const grade = allowance(reply.theoremGrade.label);
    grade.title = `The kernel recorded the theorem at grade ${reply.theoremGrade.label}: the world its proof needed`;
    line.append(grade);
    box.append(line);
  }
  return box;
}

/** Why the state shown failed: the message in prose, any further lines as they were printed, and links to its method and place. */
function failureView(reply, interactive) {
  const { diagnostic } = reply;
  const box = element('section', undefined, 'outcome failure');
  box.setAttribute('aria-label', 'Failure');
  const head = element('div', undefined, 'outcome-head');
  head.append(element('span', '✗', 'outcome-mark'), element('span', reply.phase === 'failed' ? 'The step failed'
    : reply.observations?.length ? 'A later command failed' : 'Checking failed', 'outcome-title'));
  const where = diagnostic.range?.start;
  if (where && interactive) {
    head.append(link(cite(reply.uri, where), () => send(messages.location, { line: where.line, character: where.character }),
      'Go to the failure in the source', 'place'));
  }
  box.append(head);
  const [first, ...rest] = diagnostic.message.split('\n');
  const message = element('p', undefined, 'outcome-detail');
  // A method's failure names the method first, as `blast: …`; it links to the method's documentation.
  const method = diagnostic.code === 'proof.failed' ? /^([\w.']+): /.exec(first) : null;
  if (method && interactive) {
    message.append(link(method[1], () => send(messages.entity, { kind: 'method', name: method[1] }), `Open the method ${method[1]}`, 'method'),
      first.slice(method[1].length));
  } else message.append(first);
  box.append(message);
  if (rest.some(line => line.trim())) box.append(element('pre', rest.join('\n'), 'outcome-lines'));
  return box;
}

/** Checking still to finish, with nothing earlier to show. */
function waitingView(reply) {
  const box = element('section', undefined, 'outcome waiting');
  box.append(element('div', undefined, 'progress'),
    element('p', reply.state === states.paused ? 'Checking is paused for this theory.' : 'Checking this theory…', 'outcome-detail'));
  return box;
}

/** A text button styled as a link. */
function link(label, action, title, className) {
  const node = button(label, action, false, title);
  node.className = `link ${className}`;
  return node;
}

/** A small button showing an icon, named by [label] for those who cannot see it. */
function tool(icon, label, action) {
  const node = button('', action, false, label);
  node.className = 'tool';
  node.setAttribute('aria-label', label);
  node.append(element('span', undefined, `icon ${icon}`));
  return node;
}

/** The header's parts, made once and then updated in place, so that a control keeps the focus across renders. */
const headerParts = (() => {
  let parts;
  return () => {
    if (parts) return parts;
    parts = {
      bar: document.getElementById('bar'),
      state: element('span', undefined, 'state'), mark: element('span', undefined, 'state-mark'), word: element('span', undefined, 'state-word'),
      stepper: element('span', undefined, 'stepper'),
      previous: link('‹', () => send(messages.step, { delta: -1 }), 'Previous step', 'arrow'),
      choose: link('', () => send(messages.steps), undefined, 'step-number'),
      next: link('›', () => send(messages.step, { delta: 1 }), 'Next step', 'arrow'),
      place: link('', () => send(messages.source), 'Go to this place in the source', 'place'),
      follow: tool('follow', 'Follow the cursor', () => send(state.follow ? 'stopFollowing' : 'follow')),
      pin: tool('pin', 'Pin this place', () => send(messages.pin)),
      help: button('?', () => toggleKeys(), false, 'Keyboard')
    };
    parts.mark.setAttribute('aria-hidden', 'true');
    parts.help.className = 'tool help';
    parts.help.setAttribute('aria-label', 'Keyboard');
    parts.help.setAttribute('aria-controls', 'keys');
    parts.help.setAttribute('aria-expanded', 'false');
    parts.state.append(parts.mark, parts.word);
    parts.stepper.append(parts.previous, parts.choose, parts.next);
    const tools = element('span', undefined, 'tools');
    tools.append(parts.follow, parts.pin, parts.help);
    parts.bar.append(parts.state, parts.stepper, parts.place, tools);
    return parts;
  };
})();

/** The state of a reply as the header shows it: a mark, a word, and the class that colours them. */
function status(reply, pin) {
  if (reply.stale && (pin || state.failure)) return { kind: 'stale', mark: '◌', word: 'Out of date' };
  if (reply.stale) return reply.waiting ? { kind: 'checking', word: 'Checking…' } : { kind: 'stale', mark: '◌', word: reply.edited ? 'Editing' : 'Out of date' };
  switch (reply.state) {
    case states.checked: return { kind: 'checked', mark: '✓', word: 'Checked' };
    case states.failed: return { kind: 'failed', mark: '✗', word: reply.phase === 'failed' ? 'Step failed' : 'Failed' };
    case states.paused: return { kind: 'paused', mark: '‖', word: 'Paused' };
    default: return { kind: 'checking', word: 'Checking…' };
  }
}

/** The header, one line: the state, the step with its controls, the place in the source, and the view's tools. */
function header(reply, model, pin) {
  const parts = headerParts();
  parts.bar.hidden = !reply;
  if (!reply) { announce(''); return; }
  const shown = status(reply, pin);
  parts.state.className = `state ${shown.kind}`;
  parts.mark.textContent = shown.mark ?? '';
  parts.word.textContent = shown.word;
  const stepping = !pin && reply.phase && reply.observations?.length;
  parts.stepper.hidden = !stepping;
  if (stepping) {
    parts.previous.disabled = !available(reply) || reply.observation <= 0;
    parts.next.disabled = !available(reply) || reply.observation >= reply.observations.length - 1;
    parts.choose.disabled = !available(reply);
    parts.choose.textContent = `${reply.observation + 1}/${reply.observations.length}`;
    parts.choose.title = `Step ${reply.observation + 1} of ${reply.observations.length}, ${phases[reply.phase] || reply.phase}: choose a step to show`;
    parts.choose.setAttribute('aria-label', parts.choose.title);
  }
  parts.place.hidden = !reply.position;
  if (reply.position) parts.place.textContent = cite(reply.uri, reply.position);
  parts.follow.setAttribute('aria-pressed', String(state.follow));
  parts.follow.title = state.follow ? 'Following the cursor: choose to keep this state' : 'Not following the cursor: choose to follow it';
  parts.pin.hidden = !!pin;
  parts.pin.disabled = !available(reply);
  roveTools();
  const count = reply.goals?.length ?? 0;
  announce(`${pin ? `Pin ${pin.id}: ` : ''}${shown.word}, ${model?.notepad ? 'notepad' : `${count} ${count === 1 ? 'goal' : 'goals'}`}`);
}

/** The header's controls are a toolbar, one tab stop that ← and → move along. */
const usable = node => !node.disabled && !node.closest('[hidden]');
const tools = () => [...headerParts().bar.querySelectorAll('button')].filter(usable);

function roveTools(target) {
  const shown = tools();
  const chosen = target ?? shown.find(node => node.tabIndex === 0) ?? shown[0];
  for (const node of headerParts().bar.querySelectorAll('button')) node.tabIndex = node === chosen ? 0 : -1;
  return chosen;
}

document.getElementById('keys').hidden = true;

/** The keys of the view, listed on request rather than always. */
function toggleKeys(open = document.getElementById('keys').hidden) {
  const keys = document.getElementById('keys');
  const help = headerParts().help;
  keys.hidden = !open;
  help.setAttribute('aria-expanded', String(open));
  if (!open) return;
  keys.replaceChildren(element('div', 'Keyboard', 'heading'));
  const list = element('dl');
  const pinned = selectedPin !== undefined;
  const entries = [
    ...(pinned ? [] : [['[  ]', 'previous and next step'], ['← →', 'move along the step strip or the toolbar']]),
    ['↑ ↓', 'move between the judgement and the facts'], ['→', 'visit the names in a row'],
    ['Enter', pinned ? 'open the visited name' : 'insert the fact’s name, or open the visited name'],
    ['Esc', 'back to the source'], [`${graded.mac ? '⌘' : 'Ctrl'}-click`, 'open a name']];
  for (const [key, meaning] of entries) list.append(element('dt', key), element('dd', meaning));
  keys.append(list);
}

const strip = document.getElementById('steps');
/** The narrowest a segment is drawn, with the gap after it, in pixels. */
const segmentWidth = 6;
/** The phase a run of steps is drawn with: the most notable one among them. */
const notable = ['failed', 'finalised', 'after', 'before'];
let stepping;

function describeSteps(first, last) {
  const { observations } = stepping;
  if (first !== last) return `Steps ${first + 1} to ${last + 1} of ${observations.length}`;
  const observation = observations[first];
  return `Step ${first + 1} of ${observations.length}: ${phases[observation.phase] || observation.phase}, `
    + `${observation.goalCount} ${observation.goalCount === 1 ? 'goal' : 'goals'}`;
}

/** The segments for the strip's width: one per step, or one per run of steps when they do not all fit. */
function drawSteps() {
  const { observations, observation } = stepping;
  const per = Math.max(1, Math.ceil(observations.length * segmentWidth / (strip.clientWidth || Infinity)));
  const runs = [];
  for (let first = 0; first < observations.length; first += per) runs.push(observations.slice(first, first + per));
  while (strip.children.length > runs.length) strip.removeChild(strip.children[strip.children.length - 1]);
  while (strip.children.length < runs.length) strip.append(element('span', undefined, 'segment'));
  runs.forEach((run, index) => {
    const segment = strip.children[index];
    const phase = notable.find(each => run.some(step => step.phase === each)) || run[0].phase;
    const shown = run.some(step => step.id === observation);
    segment.className = `segment ${phase}${shown ? ' current' : ''}`;
    segment.dataset.observation = String(shown ? observation : run[0].id);
    segment.title = describeSteps(run[0].id, run.at(-1).id);
  });
}

/** The proof's steps as a strip: a slider, and so one tab stop that ← and → move
    along. Each segment is drawn by its phase, the shown one ringed. The strip is
    kept and its segments updated in place, so that it keeps the focus across renders. */
function stepsView(reply) {
  stepping = reply?.observations?.length >= 2 ? reply : undefined;
  strip.hidden = !stepping;
  if (!stepping) return;
  const { observations, observation } = stepping;
  strip.tabIndex = 0;
  strip.setAttribute('aria-valuemin', '1');
  strip.setAttribute('aria-valuemax', String(observations.length));
  strip.setAttribute('aria-valuenow', String(observation + 1));
  strip.setAttribute('aria-valuetext', describeSteps(observation, observation));
  strip.setAttribute('aria-disabled', String(!available(stepping)));
  drawSteps();
}

/** Show the step [id], kept within the proof, when the shown state can be stepped through. */
function goToStep(id) {
  if (!stepping || !available(stepping)) return;
  const target = Math.max(0, Math.min(stepping.observations.length - 1, id));
  if (target !== stepping.observation) send(messages.observation, { id: target });
}

strip.addEventListener('click', event => {
  const segment = event.target.closest?.('.segment');
  if (segment) goToStep(Number(segment.dataset.observation));
});
strip.addEventListener('keydown', event => {
  if (!stepping || event.metaKey || event.ctrlKey || event.altKey) return;
  const at = stepping.observation;
  const target = { ArrowLeft: at - 1, ArrowDown: at - 1, ArrowRight: at + 1, ArrowUp: at + 1,
    PageDown: at - 10, PageUp: at + 10, Home: 0, End: stepping.observations.length - 1 }[event.key];
  if (target === undefined) return;
  event.preventDefault();
  goToStep(target);
});
if (typeof ResizeObserver === 'function') new ResizeObserver(() => { if (stepping) drawSteps(); }).observe(strip);

/** What the view has to say beside the goals. Edits to the cursor's theory show in the header alone, so typing never flashes a warning. */
function notice(reply, pin) {
  const box = document.getElementById('notice');
  // A live region: rebuilt, and so announced again, only when what it says changes.
  const said = JSON.stringify([!!reply, pin?.id, state.message, state.failure, state.result?.message, pin && reply.stale, reply?.state,
    reply?.message, !!reply?.diagnostic, reply?.traceTruncated]);
  if (said === noticed) return;
  noticed = said;
  box.replaceChildren();
  // An action that failed says why, beside whatever else is shown.
  if (state.result?.message) box.append(element('p', state.result.message, 'callout error'));
  // So does a failure to read the state at the cursor, which would otherwise leave the view waiting.
  if (!pin && state.failure) {
    const callout = element('div', undefined, 'callout error');
    const actions = element('div', undefined, 'actions');
    actions.append(button('Try again', () => send(messages.retry), false, 'Ask for the state at the cursor again'),
      button('Show the output', () => send(messages.showOutput), false, 'Show the Graded output channel'));
    callout.append(element('p', state.failure), actions);
    box.append(callout);
    return;
  }
  if (!reply && state.message) { box.append(element('p', state.message, 'empty')); return; }
  if (pin && reply.stale) {
    const callout = element('div', undefined, 'callout warning');
    callout.append(element('span', pin.tracked
      ? `Pin ${pin.id} is out of date: its theory has changed since it was last checked here.`
      : `Frozen state ${pin.id} is out of date: its theory has changed since it was taken.`));
    const actions = element('span', undefined, 'actions');
    if (pin.tracked) actions.append(button('Check again', () => send(messages.recheckPin, { id: pin.id }), false, 'Ask for the state at this pin again'));
    actions.append(button('Show the cursor', () => {
      selectedPin = undefined;
      rendered = undefined;
      renderCurrent();
      send(messages.follow);
    }, false, 'Leave this pin and follow the cursor'));
    callout.append(actions);
    box.append(callout);
    return;
  }
  const message = state.message || (reply?.state !== states.failed || !reply?.diagnostic ? reply?.message : undefined);
  if (message) box.append(element('p', message, 'quiet'));
  if (reply?.traceTruncated) box.append(element('p', 'Execution history is truncated; the whole proof was still checked.', 'quiet'));
}

/** Pinned states as a row of tabs after the cursor's, of which only the selected one is in the tab order.
    A pin's tab names it by number and place; its ✕, shown on hover, and Delete remove it. */
function pinsView() {
  const tabs = document.getElementById('pins');
  const goals = document.getElementById('goals');
  const focused = tabs.contains(document.activeElement);
  tabs.replaceChildren();
  const pins = state.pins || [];
  if (!pins.length) { selectedPin = undefined; goals.removeAttribute('role'); return; }
  goals.setAttribute('role', 'tabpanel');
  if (selectedPin !== undefined && !pins.some(pin => pin.id === selectedPin)) selectedPin = undefined;
  const tab = (id, label, title) => {
    const node = button('', () => { selectedPin = id; rendered = undefined; renderCurrent(); }, false, title);
    node.className = 'tab';
    node.setAttribute('role', 'tab');
    node.setAttribute('aria-selected', String(selectedPin === id));
    node.setAttribute('aria-controls', 'goals');
    node.setAttribute('aria-label', label);
    node.tabIndex = selectedPin === id ? 0 : -1;
    return node;
  };
  const cursor = tab(undefined, 'Cursor', 'The state at the cursor');
  cursor.append(element('span', undefined, 'icon follow'), 'Cursor');
  tabs.append(cursor);
  for (const pin of pins) {
    const place = cite(pin.snapshot.uri, pin.snapshot.position);
    const kind = pin.tracked ? 'Pin' : 'Frozen state';
    const node = tab(pin.id, `${kind} ${pin.id}, ${place}${pin.stale ? ', out of date' : ''}`,
      `${kind} ${pin.id} at ${place}: ${pin.tracked ? 'a place followed through edits' : 'a state kept as it was'}${pin.stale ? '; out of date' : ''}`);
    node.dataset.pin = String(pin.id);
    node.setAttribute('aria-keyshortcuts', 'Delete');
    node.classList.toggle('stale', !!pin.stale);
    node.append(element('span', undefined, `icon ${pin.tracked ? 'pin' : 'frozen'}`), element('span', `${pin.id}`, 'number'),
      element('span', place.replace(/:\d+$/, ''), 'where'));
    if (pin.stale) node.append(element('span', '◌', 'mark'));
    const remove = button('✕', () => send(messages.unpin, { id: pin.id }), false, `Remove ${kind.toLowerCase()} ${pin.id} (Delete)`);
    remove.className = 'close';
    remove.tabIndex = -1;
    remove.setAttribute('aria-hidden', 'true');
    const segment = element('span', undefined, 'segment');
    segment.setAttribute('role', 'presentation');
    segment.append(node, remove);
    tabs.append(segment);
  }
  // Selecting a tab from the keyboard rebuilds the tabs; the focus stays on the selected one.
  if (focused) [...tabs.querySelectorAll('.tab')].find(node => node.tabIndex === 0)?.focus();
}

/** What can be done with the selected pin, on one line under the tabs. */
function pinActions(pin) {
  const bar = element('div', undefined, 'pin-bar');
  bar.append(element('span', pin.tracked ? `Pin ${pin.id}, followed through edits` : `Frozen state ${pin.id}, kept as it was taken`, 'quiet'));
  const actions = element('span', undefined, 'pin-actions');
  actions.append(link('Go to source', () => send(messages.pinSource, { id: pin.id }), 'Go to this place in the source', 'action'),
    link('Compare with cursor', () => send(messages.compare, { id: pin.id }), 'Show what differs from the state at the cursor', 'action'),
    link('Remove', () => send(messages.unpin, { id: pin.id }), `Remove this ${pin.tracked ? 'pin' : 'frozen state'}`, 'action'));
  actions.children[1].disabled = !state.current;
  bar.append(actions);
  return bar;
}

/** The comparison of [pin] with the cursor's state: each line removed or added, by section, its terms coloured. */
function compareView(pin, difference) {
  const box = element('section', undefined, 'compare');
  box.setAttribute('aria-label', 'Compared with the cursor');
  const head = element('div', undefined, 'compare-head');
  const { removed, added } = difference;
  head.append(element('span', 'Compared with the cursor', 'heading'),
    element('span', `−${removed.length}`, 'count removed'), element('span', `+${added.length}`, 'count added'));
  const close = button('✕', () => send(messages.dismiss), false, 'Close the comparison');
  close.className = 'close';
  close.setAttribute('aria-label', 'Close the comparison');
  head.append(close);
  box.append(head);
  if (!removed.length && !added.length) { box.append(element('p', 'The goals and context are the same.', 'quiet')); return box; }
  const sections = [...new Set([...removed, ...added].map(entry => entry.section))];
  const list = element('ul', undefined, 'changes');
  for (const section of sections) {
    list.append(element('li', section, 'change-section'));
    for (const [entries, sign, kind] of [[removed, '−', 'removed'], [added, '+', 'added']]) {
      for (const entry of entries.filter(each => each.section === section)) {
        const line = element('li', undefined, `change change-${kind}`);
        line.setAttribute('aria-label', `${kind}: ${entry.line}`);
        const content = element('span', undefined, 'change-text');
        const { item } = entry;
        if (item) {
          if (item.name) content.append(element('span', item.name, 'name'), item.separator ?? '');
          content.append(item.term ? term(item.term) : element('span', item.text ?? ''));
          if (item.grade && item.grade !== intuitionistic) content.append(chip(item.grade, 'grade', `Grade ${item.grade}`));
        }
        line.append(element('span', sign, 'gutter'), content);
        list.append(line);
      }
    }
  }
  box.append(list);
  return box;
}

/** The rows the arrow keys move along: the focused goal's judgement, every fact shown, and the summary of every fold. */
function rows() {
  return [...document.getElementById('goals').querySelectorAll('.row')]
    .filter(line => !(line.matches('summary') ? line.parentNode.parentNode : line).closest('details:not([open])'));
}

/** Put one shown row in the tab order: [target], else the one there already, else the first; focus it when asked. */
function rove(target, focus = false) {
  const shown = rows();
  const chosen = target ?? shown.find(line => line.tabIndex === 0) ?? shown[0];
  for (const line of document.getElementById('goals').querySelectorAll('.row')) line.tabIndex = line === chosen ? 0 : -1;
  if (chosen && focus) { chosen.focus(); chosen.scrollIntoView({ block: 'nearest' }); }
}

function renderCurrent() {
  const selection = window.getSelection();
  if (selection && !selection.isCollapsed && document.getElementById('goals').contains(selection.anchorNode)) {
    delayed = true; return;
  }
  delayed = false;
  const pin = selectedPin === undefined ? undefined : (state.pins || []).find(pin => pin.id === selectedPin);
  if (!pin) selectedPin = undefined;
  graded.setContext({ revision: state.revision, ...(pin ? { pin: pin.id } : {}) });
  // A new revision of the same presentation, as each edit makes, rebuilds nothing.
  const key = JSON.stringify([state.current, state.model, state.message, state.failure, state.follow, state.pins, state.result, selectedPin]);
  if (key === rendered) return;
  rendered = key;
  graded.hide();
  const reply = pin ? { ...pin.snapshot, stale: pin.stale || pin.snapshot.stale } : state.current;
  const model = pin ? pin.model : state.model;
  // Goals are numbered afresh in each proof, so another proof's open goals are forgotten.
  const shownProof = JSON.stringify([reply?.uri, reply?.proofRange?.start]);
  if (shownProof !== proof) {
    proof = shownProof;
    for (const key of opened.keys()) if (key.startsWith('goal:')) opened.delete(key);
  }
  header(reply, model, pin);
  stepsView(pin ? undefined : reply);
  notice(reply, pin);
  pinsView();
  const goals = document.getElementById('goals');
  // The rebuilt rows keep the place of the tab stop, and the focus if a row had it.
  const before = rows();
  const active = document.activeElement?.closest?.('.row');
  const focused = before.indexOf(active);
  const place = focused >= 0 ? focused : Math.max(0, before.findIndex(line => line.tabIndex === 0));
  goals.replaceChildren();
  if (pin) {
    goals.append(pinActions(pin));
    if (state.result?.difference && state.result.pin === pin.id) goals.append(compareView(pin, state.result.difference));
  }
  if (reply && model) goals.append(goalsView(reply, model, !pin));
  const after = rows();
  rove(after[Math.min(place, after.length - 1)], focused >= 0);
  if (!reply) toggleKeys(false);
}

function update(next) {
  state = next;
  colours(state.colours);
  renderCurrent();
  const difference = state.result?.difference;
  if (difference) announce(`Compared with the cursor: ${difference.removed.length} removed, ${difference.added.length} added`);
}

document.addEventListener('selectionchange', () => { if (delayed && window.getSelection()?.isCollapsed) renderCurrent(); });
// On a row: ↑ and ↓ move along the rows, Home and End to either end, Enter inserts a fact's name, and → and ← open and close a fold.
document.getElementById('goals').addEventListener('keydown', event => {
  const line = event.target;
  if (!line.classList?.contains('row') || event.metaKey || event.ctrlKey || event.altKey) return;
  const shown = rows();
  const index = shown.indexOf(line);
  const target = { ArrowDown: shown[index + 1], ArrowUp: shown[index - 1], Home: shown[0], End: shown.at(-1) }[event.key];
  if (target) { event.preventDefault(); rove(target, true); }
  // A folded summary opens on →, and an open one closes on ←; → on an open one visits its names.
  else if (line.matches('summary') && (event.key === 'ArrowRight') !== line.parentNode.open
    && (event.key === 'ArrowRight' || event.key === 'ArrowLeft')) {
    event.preventDefault();
    line.parentNode.open = !line.parentNode.open;
  } else if (event.key === 'Enter' && line.dataset.name) { event.preventDefault(); send(messages.insertName, { name: line.dataset.name }); }
});
// On a tab: ← and → select the one beside it, wrapping round, Home and End the first and last, and Delete removes a pin.
document.getElementById('pins').addEventListener('keydown', event => {
  const tabs = [...document.getElementById('pins').querySelectorAll('.tab')];
  const index = tabs.indexOf(event.target);
  if (index < 0 || event.metaKey || event.ctrlKey || event.altKey) return;
  if ((event.key === 'Delete' || event.key === 'Backspace') && event.target.dataset.pin) {
    event.preventDefault();
    send(messages.unpin, { id: Number(event.target.dataset.pin) });
    return;
  }
  const target = { ArrowRight: tabs[(index + 1) % tabs.length], ArrowLeft: tabs[(index + tabs.length - 1) % tabs.length],
    Home: tabs[0], End: tabs.at(-1) }[event.key];
  if (target) { event.preventDefault(); target.click(); }
});
// On the toolbar: ← and → move between its controls, Home and End to either end.
document.getElementById('bar').addEventListener('keydown', event => {
  if (event.metaKey || event.ctrlKey || event.altKey) return;
  const shown = tools();
  const index = shown.indexOf(event.target);
  if (index < 0) return;
  const target = { ArrowRight: shown[index + 1], ArrowLeft: shown[index - 1], Home: shown[0], End: shown.at(-1) }[event.key];
  if (target) { event.preventDefault(); roveTools(target).focus(); }
});
document.getElementById('bar').addEventListener('focusin', event => { if (tools().includes(event.target)) roveTools(event.target); });
// Keys while the view has the focus: [ and ] step through the proof; Escape closes the list of keys, or returns to the source.
document.addEventListener('keydown', event => {
  const typing = event.target.matches?.('input, textarea');
  if (event.key === 'Escape' && !document.getElementById('keys').hidden) {
    event.preventDefault(); toggleKeys(false); headerParts().help.focus(); return;
  }
  if (event.key === 'Escape') { event.preventDefault(); if (typing) event.target.blur(); send(messages.returnFocus); return; }
  if (delayed || selectedPin !== undefined || typing || event.metaKey || event.ctrlKey || event.altKey) return;
  if (event.key === '[' || event.key === ']') { event.preventDefault(); send(messages.step, { delta: event.key === '[' ? -1 : 1 }); }
});
window.addEventListener('message', event => { if (event.data?.type === messages.state) update(event.data); });
send(messages.ready);
