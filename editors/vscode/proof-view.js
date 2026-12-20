'use strict';

const { states } = require('./media/protocol');
const { contextSections, itemText, localeNote } = require('./proof-model');

/** A reply belongs to one exact buffer version and cursor request. */
function isCurrent(reply, expected, sequence) {
  return reply && reply.uri === expected.uri && reply.version === expected.version
    && sequence === expected.sequence;
}

/** Plain text keeps mathematical names and diagnostics out of HTML contexts. Its words are the Goals view's,
    and each goal is written as a graded judgement, ⊢ φ @ ℓ. */
function render(reply) {
  const state = reply.state === states.failed ? (reply.phase === 'failed' ? 'Step failed' : 'Failed')
    : { checked: 'Checked', checking: 'Checking', pending: 'Checking', paused: 'Paused' }[reply.state] || 'Unavailable';
  const lines = [state, ''];
  if (reply.message) lines.push(reply.message, '');
  const context = reply.context;
  if (context) {
    lines.push(context.goalFree ? 'Notepad context' : reply.focused ? 'Structured context entering this method' : 'Structured context', '');
    for (const { label, items } of contextSections(context)) {
      lines.push(label);
      for (const item of items) lines.push(`  ${itemText(item)}`);
    }
    lines.push('');
  }
  const goals = reply.goals || [];
  if (goals.length === 0) {
    lines.push(context?.goalFree ? 'This notepad has no goal, and its facts are not published.'
      : reply.state === states.checked ? 'No open goals at this position.' : 'No proof state is available at this position.');
  }
  goals.forEach((goal, index) => {
    lines.push(`Goal ${index + 1} of ${goals.length}`, '');
    for (const variable of goal.variables || []) lines.push(`${variable.name} : ${variable.type.text}`);
    if (goal.variables?.length) lines.push('');
    for (const assumption of goal.assumptions || []) lines.push(`${assumption.name || 'assumption'} : ${assumption.proposition.text}`);
    const note = localeNote(goal.localeFacts);
    if (note) lines.push(note);
    if (goal.assumptions?.length || note) lines.push('');
    lines.push(`⊢ ${goal.conclusion.text} @ ${goal.grade}`, '');
  });
  return lines.join('\n');
}

module.exports = { isCurrent, render };
