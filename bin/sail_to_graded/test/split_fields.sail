/* A bitfield whose field is written as adjacent ranges, as the model's
   PMEVTYPER_EL0_Type writes evtCount, read as the slice of the whole
   range. */

bitfield EventType : bits(64) = {
    P : 31,
    evtCount : (15 .. 10 @ 9 .. 0)
}

register EVENT_TYPE : EventType

val EventCount : unit -> bits(16)

function EventCount () = EVENT_TYPE[evtCount]

/* The field of an entry of a register of such fields, as the model's
   PMUEvent reads PMEVTYPER_EL0[idx][evtCount]. */

register EVENT_TYPES : vector(4, EventType)

val EventCountMatches : forall 'idx, 0 <= 'idx & 'idx < 4. (bits(16), int('idx)) -> bool

function EventCountMatches (event, idx) = EVENT_TYPES[idx][evtCount] == event
