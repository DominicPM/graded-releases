// @ts-check
'use strict';

/**
 * The Goals view: the proof state at the cursor, or at a pinned place, with
 * its structured context presented once, and the step before it for
 * comparison.
 */
const { View } = require('./webview');
const { available, difference, contextLabels, presentation, moveAnchor } = require('../proof-model');
const { messages, states } = require('../media/protocol');

/** The page's messages that act on the displayed proof, or on a pin, through the extension. */
const forwarded = Object.freeze([messages.source, messages.observation, messages.steps, messages.entity, messages.documentation,
  messages.insertName, messages.returnFocus, messages.step, messages.follow, messages.stopFollowing, messages.location]);

/** The actions that belong to the cursor's proof state, never to a pin's. @type {Set<string>} */
const cursorActions = new Set([messages.step, messages.steps, messages.observation, messages.insertName]);

/** How many proof states the view keeps, which is as many as its row of pins can show. */
const pinLimit = 8;

class GoalsView extends View {
  /** [action] validates the snapshot. Webview actions must also name the
      presentation revision they saw, since selected text can defer rendering. */
  constructor(vscode, extensionUri, action, report) {
    super(vscode, extensionUri, {
      title: 'Goals', scripts: ['goals.js'],
      body: `<div id="top"><header id="bar" role="toolbar" aria-label="Proof state"></header>
        <div id="keys" class="popover" role="group" aria-label="Keyboard" hidden></div>
        <div id="steps" role="slider" aria-label="Proof step" aria-describedby="steps-legend" hidden></div>
        <div id="pins" role="tablist" aria-label="Pinned states"></div></div>
        <p id="steps-legend" class="visually-hidden">Thin marks are states before a step, thick ones states after it;
          a hatched mark is a step that failed and a tall one the finished theorem. The shown step is ringed.</p>
        <div id="announcement" class="visually-hidden" role="status" aria-live="polite"></div>
        <div id="notice" role="status" aria-live="polite"></div>
        <main id="goals" aria-label="Goals"></main>`
    }, report);
    this.id = 'graded.goals';
    this.action = action;
    this.pins = [];
    this.follow = true;
    this.nextPin = 1;
    this.revision = 0;
    this.message = 'Open a Graded theory and place the cursor in a proof.';
    /** @param {number} id */
    const pinNamed = id => this.pins.find(pin => pin.id === id);
    this.accept({
      ...Object.fromEntries(forwarded.map(kind => [kind, message => this.forward(message)])),
      [messages.unpin]: message => { this.pins = this.pins.filter(pin => pin.id !== message.id); this.result = undefined; this.publish(); },
      [messages.compare]: message => {
        if (message.revision !== this.revision) return;
        const pin = pinNamed(message.id);
        if (pin && this.current) this.result = { difference: difference(pin.snapshot, this.current), pin: pin.id };
        this.publish();
      },
      [messages.pin]: message => { if (message.revision === this.revision && available(this.current)) this.pin(true); },
      [messages.dismiss]: () => { this.result = undefined; this.publish(); },
      [messages.retry]: () => this.action(messages.retry),
      [messages.recheckPin]: async message => {
        const pin = pinNamed(message.id);
        if (pin?.tracked && message.revision === this.revision) await this.action(messages.recheckPin, pin.snapshot);
      },
      [messages.pinSource]: async message => {
        const pin = message.revision === this.revision ? pinNamed(message.id) : undefined;
        if (pin) await this.action(messages.source, pin.snapshot);
      }
    });
  }

  state() {
    const model = reply => reply ? presentation(reply, reply === this.current ? this.previous : undefined) : undefined;
    return { revision: this.revision, current: this.current, model: model(this.current), message: this.message, failure: this.failure,
      pins: this.pins.map(pin => ({ ...pin, snapshot: { ...pin.snapshot, stale: pin.stale || pin.snapshot.stale }, model: model(pin.snapshot) })),
      follow: this.follow, result: this.result, labels: contextLabels };
  }

  /**
   * An action on the proof state the page rendered at its message's
   * revision, or on the pin it names. Pins preserve an observation:
   * navigation and inspection describe that snapshot, while stepping and
   * inserting belong to the cursor.
   * @param {import('./webview').Message} message
   */
  async forward(message) {
    if (message.revision !== this.revision) return;
    if (message.pin === undefined) { await this.action(message.type, this.current, message); return; }
    const pin = this.pins.find(pin => pin.id === message.pin);
    if (!pin || cursorActions.has(message.type)) return;
    await this.action(message.type, { ...pin.snapshot, stale: pin.stale || pin.snapshot.stale }, message);
  }

  failed(error) {
    this.showResult({ message: String(error.message || error) });
    this.report(error);
  }

  /** Follow the cursor or stop, and say whether that changed anything. */
  setFollow(following) {
    if (this.follow === following) return false;
    this.follow = following;
    this.publish();
    return true;
  }

  /** Keep the displayed state: [tracked] follows its place through edits, otherwise it is frozen. */
  pin(tracked) {
    if (!available(this.current)) return;
    if (this.pins.length >= pinLimit) { this.showResult({ message: `At most ${pinLimit} states can be kept. Remove one to keep another.` }); return; }
    this.pins.push({ id: this.nextPin++, tracked, snapshot: this.current, anchor: this.current.position, stale: false });
    this.publish();
  }

  /** Carry the pins in document [uri] through edits. A pin whose place was deleted has nowhere left to follow, so it keeps what it last showed as a frozen state. */
  relocatePins(uri, changes) {
    for (const pin of this.pins) {
      if (!pin.tracked || pin.snapshot.uri !== uri) continue;
      pin.anchor = moveAnchor(pin.anchor, changes);
      if (!pin.anchor) pin.tracked = false;
    }
  }

  /** A refreshed pin is a new presentation, even while selected text defers rendering. */
  updatePin(id, snapshot, stale) {
    const pin = this.pins.find(pin => pin.id === id);
    if (!pin) return;
    ++this.revision;
    pin.snapshot = snapshot;
    pin.stale = stale;
    // A comparison with this pin no longer describes it; anything else on show still does.
    if (this.result?.pin === id) this.result = undefined;
    this.publish();
  }

  /** Show a reply for the cursor; [force] shows it even when not following the cursor.
      While the theory shown is being checked again its replies hold no goals: the state
      shown before stays, marked out of date and waiting, rather than vanishing at each edit. */
  update(reply, force = false) {
    if (!this.follow && !force) return;
    ++this.revision;
    const waiting = (reply.state === states.pending || reply.state === states.checking) && !reply.goals?.length && !reply.context && !reply.diagnostic;
    this.message = undefined;
    this.failure = undefined;
    this.result = undefined;
    if (waiting && this.current?.uri === reply.uri && this.current.goals?.length) {
      this.current = { ...this.current, stale: true, waiting: reply.state };
    } else {
      this.current = reply;
      this.previous = undefined;
    }
    this.publish();
  }

  /** The state at the cursor could not be read, for the reason [failure]: what was shown stays, out of date.
      A view not following the cursor is showing something else, and is left alone. */
  requestFailed(failure) {
    if (!this.follow) return;
    ++this.revision;
    this.failure = failure;
    if (this.current) this.current = { ...this.current, stale: true };
    this.publish();
  }

  /** The observation before the current one, so the page can mark what the step changed. */
  compareWith(previous) { this.previous = previous; this.publish(); }

  clear(message) {
    ++this.revision;
    this.message = message;
    this.failure = undefined;
    if (this.current) this.current = { ...this.current, stale: true };
    this.result = undefined;
    this.publish();
  }

  /** Mark out of date what is shown from the documents [affected] selects by URI, because they were [edited] or because the checker moved on. */
  invalidate(affected, edited = false) {
    const currentChanged = !!this.current && !this.current.stale && affected(this.current.uri);
    const pins = this.pins.filter(pin => !pin.stale && affected(pin.snapshot.uri));
    if (!currentChanged && !pins.length) return;
    ++this.revision;
    if (currentChanged) this.current = { ...this.current, stale: true, edited };
    this.result = undefined;
    for (const pin of pins) pin.stale = true;
    this.publish();
  }

}

module.exports = { GoalsView };
