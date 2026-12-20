/* Memory accesses through Sail's concurrency interface, as sail-arm's
   PhysMemRead and PhysMemWrite make them: a request built as a record of
   the interface's own type, the outcome performed on it, and its result
   matched. */

$include <concurrency_interface/read_write_v1.sail>

enum Fault = {Fault_None, Fault_External}

union access_type = {
  Access_table : unit,
  Access_vector : bool
}

/* The other branch carries an access kind with no equality dictionary. */
union CompletionResult = {
  Completed : unit,
  Pending : Access_kind(access_type)
}

let COMPLETED_RESULT : CompletionResult = Completed()

function CompletionCode(result : CompletionResult) -> int =
  if result == COMPLETED_RESULT then 1 else 0

struct Summary = {
  level : bits(2)
}

val pa_bits : bits(56) -> bits(64)

function pa_bits(bv) = sail_zero_extend(bv, 64)

instantiation sail_mem_read with
  'pa = bits(56),
  'translation_summary = option(Summary),
  'arch_ak = access_type,
  'abort = Fault,
  pa_bits = pa_bits

instantiation sail_mem_write with
  'pa = bits(56),
  'translation_summary = option(Summary),
  'arch_ak = access_type,
  'abort = Fault,
  pa_bits = pa_bits

val read_request : forall 'n, 'n > 0. (int('n), bits(64), bits(56)) -> Mem_read_request('n, 64, bits(56), option(Summary), access_type)

function read_request(size, va, pa) = struct {
  access_kind = AK_explicit(struct { variety = AV_plain, strength = AS_normal }),
  va = Some(va),
  pa = pa,
  translation = None(),
  size = size,
  tag = false
}

val write_request : forall 'n, 'n > 0. (int('n), bits(64), bits(56), bits(8 * 'n)) -> Mem_write_request('n, 64, bits(56), option(Summary), access_type)

function write_request(size, va, pa, value) = struct {
  access_kind = AK_arch(Access_vector(true)),
  va = Some(va),
  pa = pa,
  translation = None(),
  size = size,
  value = Some(value),
  tag = None()
}

val load : forall 'n, 'n > 0. (int('n), bits(64), bits(56)) -> (Fault, bits(8 * 'n))

function load(size, va, pa) =
  match sail_mem_read(read_request(size, va, pa)) {
    Ok((value, _)) => (Fault_None, value),
    Err(fault) => (fault, sail_zeros(8 * size))
  }

val store : forall 'n, 'n > 0. (int('n), bits(64), bits(56), bits(8 * 'n)) -> Fault

function store(size, va, pa, value) =
  match sail_mem_write(write_request(size, va, pa, value)) {
    Ok(_) => Fault_None,
    Err(fault) => fault
  }

/* Their generated representations are not Sail records: a write request is
   a pair, and the optional tag's value is not retained. */
val ReadWriteTag : forall 'n, 'n > 0. Mem_write_request('n, 64, bits(56), option(Summary), access_type) -> option(bool)
function ReadWriteTag r = r.tag

val UpdateWriteTag : forall 'n, 'n > 0. Mem_write_request('n, 64, bits(56), option(Summary), access_type) -> Mem_write_request('n, 64, bits(56), option(Summary), access_type)
function UpdateWriteTag r = {r with tag = Some(true)}

val ReadReadSize : forall 'n, 'n > 0. Mem_read_request('n, 64, bits(56), option(Summary), access_type) -> int
function ReadReadSize r = r.size

val TaggedWriteRequest : forall 'n, 'n > 0. (int('n), bits(64), bits(56), bits(8 * 'n), option(bool)) -> Mem_write_request('n, 64, bits(56), option(Summary), access_type)
function TaggedWriteRequest(size, va, pa, value, tag) = struct {
  access_kind = AK_arch(Access_vector(true)),
  va = Some(va),
  pa = pa,
  translation = None(),
  size = size,
  value = Some(value),
  tag = tag
}

/* A decreasing-order vector lists index 1 before index 0. */
function ByteSplit(w : bits(16)) -> vector(2, bits(8)) = to_bytes_le(w)
function ByteJoin(v : vector(2, bits(8))) -> bits(16) = from_bytes_le(v)

/* A narrow payload held in a larger word emits only its own bytes. */
val BytePrefix : forall 'n, 1 <= 'n <= 8. (bits(64), int('n)) -> vector('n, bits(8))
function BytePrefix(w, n) = {
  let prefix : bits(8 * 'n) = w[8 * n - 1 .. 0];
  to_bytes_le(prefix)
}

/* The payload crosses an outcome boundary at a width with no finite
   bound in the source. Addresses still use fixed-width words. */
function CopyRuntimeBytes(n : nat, va : bits(64), pa : bits(56)) -> Fault = {
  let 'n = n;
  assert(n > 0);
  match sail_mem_read(read_request(n, va, pa)) {
    Err(fault) => fault,
    Ok((value, _)) => {
      let request : Mem_write_request('n, 64, bits(56), option(Summary), access_type) = struct {
        access_kind = AK_arch(Access_vector(true)),
        va = Some(va),
        pa = pa,
        translation = None(),
        size = n,
        value = Some(value),
        tag = None()
      };
      match sail_mem_write(request) {
        Ok(_) => Fault_None,
        Err(fault) => fault
      }
    }
  }
}

/* Runtime payloads also pass through the ordinary model-defined wrappers. */
function CopyViaWrappers(n : nat, va : bits(64), pa : bits(56)) -> Fault = {
  let 'n = n;
  assert(n > 0);
  let (fault, value) = load(n, va, pa);
  match fault {
    Fault_None => store(n, va, pa, value),
    _ => fault
  }
}

/* A branch can prove that a fixed-width slice fits a mutable payload
   whose declared width is still carried at run time. */
function StoreRuntimeSlice(n : nat, source : bits(128), va : bits(64), pa : bits(56)) -> Fault = {
  let 'n = n;
  assert(n > 0);
  var payload : bits(8 * 'n) = undefined;
  if n == 8 then {
    payload = source[63 .. 0];
    store(n, va, pa, payload)
  } else store(n, va, pa, payload)
}
