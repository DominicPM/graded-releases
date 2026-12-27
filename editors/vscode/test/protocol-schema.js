'use strict';
// The payloads of the editor protocol checked against their shapes in
// media/protocol.json, the schema the server's tests check its own payloads
// against: a test that feeds the extension a payload the server could not
// send tests nothing.
const schema = require('../media/protocol.json');

/**
 * Why [value] does not have the shape [shape] describes, as a list of
 * problems each naming the path at which it was found; empty if it does.
 * @param {any} shape
 * @param {unknown} value
 * @param {string} at
 * @returns {string[]}
 */
function problems(shape, value, at = '') {
  if (shape.$ref) return problems(schema.definitions[shape.$ref.replace('#/definitions/', '')], value, at);
  if (shape.anyOf) {
    const each = shape.anyOf.map(/** @param {any} option */ option => problems(option, value, at));
    return each.some(found => found.length === 0) ? [] : [`${at || 'the payload'} has none of its permitted shapes: ${each.map(found => found[0]).join('; ')}`];
  }
  if (shape.enum && !shape.enum.includes(value)) return [`${at || 'the payload'} is ${JSON.stringify(value)}, not one of ${shape.enum.join(', ')}`];
  const kind = value === null ? 'null' : Array.isArray(value) ? 'array'
    : Number.isInteger(value) ? 'integer' : typeof value === 'number' ? 'number' : typeof value;
  if (shape.type && shape.type !== kind) return [`${at || 'the payload'} is a ${kind}, not a ${shape.type}`];
  if (kind === 'array' && shape.items) return /** @type {unknown[]} */ (value).flatMap((item, index) => problems(shape.items, item, `${at}[${index}]`));
  if (kind === 'object' && shape.properties) {
    const record = /** @type {Record<string, unknown>} */ (value);
    const missing = (shape.required ?? []).filter(/** @param {string} name */ name => !(name in record)).map(/** @param {string} name */ name => `${at}.${name} is missing`);
    const extra = shape.additionalProperties ? [] : Object.keys(record).filter(name => !(name in shape.properties)).map(name => `${at}.${name} is not in the protocol`);
    const fields = Object.keys(record).filter(name => name in shape.properties).flatMap(name => problems(shape.properties[name], record[name], `${at}.${name}`));
    return [...missing, ...extra, ...fields];
  }
  return [];
}

/**
 * Throw unless [payload] has the shape the schema gives the notification
 * or request result [method], if it gives one.
 * @param {string} method
 * @param {unknown} payload
 */
function conform(method, payload) {
  const shape = schema.notifications[method] ?? schema.results[method];
  if (!shape) return;
  const found = problems(shape, payload);
  if (found.length > 0) throw new Error(`a ${method} payload the server could not send: ${found.join('; ')}`);
}

module.exports = { schema, problems, conform };
