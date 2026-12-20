union exception = { Refused : unit, Unexpected : unit }
register Running : bool
register Steps : nat

/* A pure loop can diverge without issuing requests. */
function Spin() -> unit = {
    while true do ();
    ()
}

/* The condition is evaluated each time in the state left by the body. */
function CountWhile(start : nat, fail_now : bool) -> nat = {
    var count : nat = start;
    while Running do {
        Steps = Steps + 1;
        if fail_now then throw(Refused());
        count = count + 1
    };
    count
}

function CountUntil(start : nat) -> nat = {
    var count : nat = start;
    repeat {
        count = count + 1
    } until not_bool(Running);
    count
}

function ReturnFromLoop(stop : bool) -> nat = {
    while Running do {
        Steps = Steps + 1;
        if stop then return(1)
    };
    2
}

/* The calling function may diverge too. A return bypasses the handler,
   while a thrown exception enters it after the writes in CountWhile. */
function RecoverCount(fail_now : bool) -> nat =
    try {
        let total = CountWhile(0, fail_now);
        if total == 0 then return(1);
        total
    } catch { Refused() => 2 }

function RecoverAll(fail_now : bool) -> nat =
    try {
        let total = CountWhile(0, fail_now);
        if total == 0 then return(1);
        total
    } catch { Refused() => 2, Unexpected() => 3 }
