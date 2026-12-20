// @ts-check
'use strict';

/** A displayed term: its text and the spans the server resolved in it. */
function validTerm(term) {
  return !!term && typeof term.text === 'string' && Array.isArray(term.spans) && term.spans.every(span => span
    && Number.isSafeInteger(span.start) && Number.isSafeInteger(span.end) && 0 <= span.start && span.start <= span.end
    && span.end <= term.text.length && typeof span.token === 'string'
    && (span.entity === undefined || (typeof span.entity.kind === 'string' && typeof span.entity.name === 'string'))
    && (span.type === undefined || typeof span.type === 'string')
    && (span.expansion === undefined || typeof span.expansion === 'string'));
}

/** Optional structured context data was added without changing snapshot identity. */
function validContext(context) {
  if (context === undefined || context === null) return true;
  const variables = xs => Array.isArray(xs) && xs.every(x => x && typeof x.name === 'string' && validTerm(x.type));
  const theorems = xs => Array.isArray(xs) && xs.every(x => x && validTerm(x.proposition)
    && x.grade && typeof x.grade.label === 'string');
  return (context.goalFree === undefined || typeof context.goalFree === 'boolean')
    && variables(context.variables) && variables(context.localParameters)
    && Array.isArray(context.facts) && context.facts.every(x => x && typeof x.name === 'string' && theorems(x.theorems))
    && theorems(context.current) && theorems(context.chained)
    && context.calculation && ['empty', 'relation', 'collection'].includes(context.calculation.kind)
    && theorems(context.calculation.theorems)
    && Array.isArray(context.cases) && context.cases.every(x => x === null || typeof x === 'string')
    && (context.deferredGoals === undefined || (Array.isArray(context.deferredGoals)
      && context.deferredGoals.every(x => Number.isSafeInteger(x) && x >= 1 && x <= context.cases.length)
      && new Set(context.deferredGoals).size === context.deferredGoals.length))
    && (context.abbreviations === undefined || (Array.isArray(context.abbreviations)
      && context.abbreviations.every(x => x && typeof x.name === 'string' && validTerm(x.term))))
    && (context.enclosingClaim === null || validTerm(context.enclosingClaim));
}

/** Validate the protocol envelope before rendering or enabling an action. */
function validReply(reply) {
  return reply && typeof reply.uri === 'string' && Number.isSafeInteger(reply.version)
    && Number.isSafeInteger(reply.generation) && reply.generation >= 0
    && documentStates.includes(reply.state)
    && validGoals(reply.goals) && validContext(reply.context);
}

/** Goals as a reply or an experiment presents them. */
function validGoals(goals) {
  return Array.isArray(goals) && goals.every(goal => goal && validTerm(goal.conclusion) && typeof goal.grade === 'string'
    && (goal.variables === undefined || goal.variables.every(x => x && typeof x.name === 'string' && validTerm(x.type)))
    && (goal.assumptions === undefined || goal.assumptions.every(x => x && typeof x.name === 'string' && validTerm(x.proposition))));
}

const { documentStates } = require('./media/protocol');

/** A snapshot that can be acted on: current, and from a check that has finished. */
const { available, cite } = require('./media/proof-state');

/** Whether two states are the same one. Observation numbers are local to a
 * proof, so inside a proof the enclosing range tells proofs of one revision
 * apart; outside a proof, where the server gives neither, the place does. A
 * session distinguishes restarted servers. */
function sameSnapshot(a, b) {
  const samePosition = (p, q) => !!p && !!q && p.line === q.line && p.character === q.character;
  const sameProof = (p, q) => !!p && !!q && samePosition(p.start, q.start) && samePosition(p.end, q.end);
  if (!a || !b || a.session !== b.session || a.uri !== b.uri || a.version !== b.version || a.generation !== b.generation) return false;
  if (a.observation === undefined && b.observation === undefined && !a.proofRange && !b.proofRange) return samePosition(a.position, b.position);
  return Number.isSafeInteger(a.observation) && a.observation === b.observation && sameProof(a.proofRange, b.proofRange);
}

/** Move a tracked anchor through simultaneous VSCode edits, or invalidate it
 * when its source is replaced. Positions and string lengths are UTF-16. */
function moveAnchor(position, changes) {
  let result = { ...position };
  const compare = (a, b) => a.line - b.line || a.character - b.character;
  for (const change of [...changes].sort((a, b) => compare(b.range.start, a.range.start))) {
    const { start, end } = change.range;
    if (compare(position, start) < 0) continue;
    if (compare(position, end) < 0) return undefined;
    const lines = change.text.split(/\r\n|\r|\n/);
    if (result.line === end.line) result.character = result.character - end.character
      + (lines.length === 1 ? start.character + lines[0].length : lines.at(-1).length);
    result.line += lines.length - 1 - (end.line - start.line);
  }
  return result;
}

/** The open locale's facts, which every goal in it holds, are counted, not listed; none goes unsaid. */
const localeNote = count => !count ? undefined : count === 1 ? '1 fact of the open locale is held but not listed'
  : `${count} facts of the open locale are held but not listed`;

/** Section labels shared by the Goals view and the plain-text view. */
const contextLabels = Object.freeze({
  localParameters: 'Local parameters', current: 'Current facts', chained: 'Chained facts',
  collection: 'Accumulated facts', relation: 'Calculation', facts: 'Named facts',
  cases: 'Pending cases', deferredGoals: 'Deferred obligations', abbreviations: 'Term abbreviations',
  enclosingClaim: 'Enclosing claim'
});

/** The structured context as labelled sections of items, in the order both
 * views present them. An item is a term or text, perhaps after a name and
 * a separator and before a grade. Empty sections are omitted. */
function contextSections(context) {
  if (!context) return [];
  const theorem = th => ({ term: th.proposition, grade: th.grade.label });
  const calculation = context.calculation.kind === 'collection' ? contextLabels.collection : contextLabels.relation;
  const sections = [
    [contextLabels.localParameters, context.localParameters.map(v => ({ name: v.name, separator: ' : ', term: v.type }))],
    [contextLabels.current, context.current.map(theorem)],
    [contextLabels.chained, context.chained.map(theorem)],
    [calculation, context.calculation.theorems.map(theorem)],
    [contextLabels.facts, context.facts.flatMap(bundle => bundle.theorems.map((th, i) =>
      ({ name: member(bundle, i), separator: ': ', ...theorem(th) })))],
    [contextLabels.cases, context.cases.flatMap((name, i) => name === null ? [] : [{ name: `goal ${i + 1}`, separator: ': ', text: name }])],
    [contextLabels.deferredGoals, (context.deferredGoals || []).map(index => ({ text: `goal ${index}` }))],
    [contextLabels.abbreviations, (context.abbreviations || []).map(x => ({ name: x.name, separator: ' = ', term: x.term }))],
    [contextLabels.enclosingClaim, context.enclosingClaim ? [{ term: context.enclosingClaim }] : []]
  ];
  return sections.filter(([, items]) => items.length).map(([label, items]) => ({ label, items }));
}

/** An item of a section as one line of text. */
const itemText = item => `${item.name ?? ''}${item.separator ?? ''}${item.term?.text ?? item.text ?? ''}${item.grade ? ` [${item.grade}]` : ''}`;

/** Consecutive variables of the same type share an entry, as in x y : ℕ. */
function grouped(variables) {
  const groups = [];
  for (const variable of variables || []) {
    const last = groups.at(-1);
    if (last && last.type.text === variable.type.text) last.names.push(variable.name);
    else groups.push({ names: [variable.name], type: variable.type });
  }
  return groups;
}

/** Everything one observation displayed, by text, to tell what the next one adds. */
function displayed(reply) {
  const texts = new Set();
  for (const goal of reply.goals || []) {
    texts.add(`⊢ ${goal.conclusion.text}`);
    for (const assumption of goal.assumptions || []) texts.add(assumption.proposition.text);
    for (const variable of goal.variables || []) texts.add(`${variable.name} : ${variable.type.text}`);
  }
  const context = reply.context;
  if (context) {
    for (const theorem of [...context.current, ...context.chained]) texts.add(theorem.proposition.text);
    for (const bundle of context.facts) for (const theorem of bundle.theorems) texts.add(theorem.proposition.text);
  }
  return texts;
}

/** A bundle member's name, as a proof cites it: laws(2) for the second of several. */
const member = (bundle, index) => `${bundle.name || 'assumption'}${bundle.theorems.length > 1 ? `(${index + 1})` : ''}`;

/**
 * What the Goals view presents for a reply, compared with the observation
 * before it. The server sends the focused goal's structured context beside
 * its assumptions, so one theorem can arrive as an assumption, as the current
 * fact and as a member of a named bundle. The presentation lists each fact
 * once, in the order it was first met, with the roles it plays as marks:
 * `this` for the current fact, `chained` for one chained into the next
 * step; an unnamed current fact is named `this` instead. Without a goal, as
 * in a notepad, the context's facts are listed on their own. A fact is
 * `fresh` when the previous observation did not display it.
 */
function presentation(reply, previous) {
  const earlier = previous ? displayed(previous) : undefined;
  const fresh = text => !!earlier && !earlier.has(text);
  const context = reply?.context;
  /** Facts listed once each: [add] records a theorem under a name or a mark, [rows] the list in the order first met. */
  const factList = () => {
    const facts = [];
    const byText = new Map();
    const add = (name, theorem, mark) => {
      const text = theorem.proposition.text;
      let row = byText.get(text);
      if (!row) {
        row = { name, proposition: theorem.proposition, grade: theorem.grade, marks: [], fresh: fresh(text) };
        byText.set(text, row);
        facts.push(row);
      }
      if (!row.name && name) row.name = name;
      if (!row.grade && theorem.grade) row.grade = theorem.grade;
      if (mark && !row.marks.includes(mark)) row.marks.push(mark);
    };
    const addContext = () => {
      if (!context) return;
      for (const theorem of context.current) add(undefined, theorem, 'this');
      for (const theorem of context.chained) add(undefined, theorem, 'chained');
      for (const bundle of context.facts) bundle.theorems.forEach((theorem, position) => add(member(bundle, position), theorem, undefined));
    };
    // An unnamed current fact is cited as this, which its name then says.
    const rows = () => facts.map(row => !row.name && row.marks.includes('this')
      ? { ...row, name: 'this', marks: row.marks.filter(mark => mark !== 'this') } : row);
    return { add, addContext, rows };
  };
  const goals = (reply?.goals || []).map((goal, index) => {
    const list = factList();
    for (const assumption of goal.assumptions || []) list.add(assumption.name, assumption, undefined);
    if (index === 0) list.addContext();
    const facts = list.rows();
    const variables = grouped(goal.variables).map(group => ({ ...group,
      fresh: group.names.some(name => fresh(`${name} : ${group.type.text}`)) }));
    const conclusionFresh = fresh(`⊢ ${goal.conclusion.text}`);
    const changed = facts.filter(row => row.fresh).length + variables.filter(group => group.fresh).length + (conclusionFresh ? 1 : 0);
    return { index, conclusion: goal.conclusion, fresh: conclusionFresh, grade: goal.grade,
      variables, facts, localeNote: localeNote(goal.localeFacts), changed };
  });
  const calculation = context && context.calculation.theorems.length
    ? { kind: context.calculation.kind, steps: context.calculation.theorems } : undefined;
  // Without a goal, as in a notepad, the context's facts are listed on their own.
  const unattached = factList();
  if (!goals.length) unattached.addContext();
  return {
    notepad: !!context?.goalFree,
    goals,
    facts: unattached.rows(),
    localeNote: goals.length ? undefined : localeNote(context?.localeFacts),
    calculation,
    cases: context ? context.cases.flatMap((name, position) => name === null ? [] : [{ goal: position + 1, name }]) : [],
    deferred: context?.deferredGoals || [],
    scope: {
      parameters: grouped(context?.localParameters),
      abbreviations: context?.abbreviations || [],
      claim: context?.enclosingClaim && context.enclosingClaim.text !== reply.goals?.[0]?.conclusion.text ? context.enclosingClaim : undefined
    },
    changed: goals[0]?.changed ?? 0
  };
}

/** Named contexts are compared as sets; goal order remains significant. */
function difference(before, after) {
  const flatten = reply => {
    const entries = (reply?.goals || []).flatMap((goal, index) => [
      ...(goal.variables || []).map(v => ({ name: v.name, separator: ' : ', term: v.type })),
      ...(goal.assumptions || []).map(h => ({ name: h.name, separator: ' : ', term: h.proposition })),
      { name: '⊢', separator: ' ', term: goal.conclusion }, { name: 'allowance', separator: ' ', text: goal.grade }
    ].map(item => ({ section: `Goal ${index + 1}`, item })));
    if (reply?.context?.goalFree) entries.push({ section: 'Notepad context' });
    for (const { label, items } of contextSections(reply?.context)) for (const item of items) entries.push({ section: label, item });
    return entries.map(entry => ({ ...entry, line: entry.item ? `${entry.section}: ${itemText(entry.item)}` : entry.section }));
  };
  const a = flatten(before); const b = flatten(after);
  const lines = entries => new Set(entries.map(entry => entry.line));
  const [had, has] = [lines(a), lines(b)];
  const unique = entries => entries.filter((entry, index) => entries.findIndex(other => other.line === entry.line) === index);
  return { removed: unique(a.filter(entry => !has.has(entry.line))), added: unique(b.filter(entry => !had.has(entry.line))) };
}

module.exports = { available, validTerm, validReply, sameSnapshot, moveAnchor, difference, contextLabels, contextSections, itemText, cite,
  localeNote, presentation };
