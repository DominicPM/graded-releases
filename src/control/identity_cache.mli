(** Small domain-local caches of values recomputable from immutable keys,
    usually compared by physical identity. Each domain keeps its own entries,
    the most recently used first, and an idle domain drops them
    ({!Domain_cache}), so a cache neither shares state between domains nor
    pins a finished request. *)
type ('key, 'value) t

val create : capacity:int -> same:('key -> 'key -> bool) -> ('key, 'value) t
(** A cache holding at most [capacity] entries per domain, finding a key by
    [same]. Registers with {!Domain_cache}, so call it at module level only. *)

val find_or_compute : ('key, 'value) t -> 'key -> (unit -> 'value) -> 'value
(** The value cached for the key, or else [compute ()], remembered as the
    newest entry, the least recently used leaving when the cache is full: a
    key found is used again, and becomes the newest entry. The computation
    may use the cache itself. If it raises, nothing is remembered. It
    charges no work budget ({!Work_budget.uncharged}): the keys are a
    theory's declarations, and a computation is charged alike whether an
    earlier one left the value here or not. *)
