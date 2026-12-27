(** The harness's verdicts are exit statuses that the test runner relies on:
    an executable that checked nothing fails, a failure is never hidden by
    the way the executable ends, every test module linked into one
    executable runs whatever the ones before it found, and assertions made
    from another domain are counted and named under the block that spawned
    it. Each case runs this executable again, as a child given the case's
    name. *)
open Graded
open Graded_host
open Check

let child = function
  | "silent" -> ()
  | "empty module" -> run "first module" (fun () -> check "holds" true); finish (); finish ()
  | "two halves" ->
      (* The first module uses the limit of one second that the case sets
         until 0.4 seconds are left, and the second then uses 0.5 seconds. *)
      run "first module" (fun () ->
          while (Unix.getitimer Unix.ITIMER_PROF).it_value > 0.4 do () done;
          check "holds" true);
      finish ();
      run "second module" (fun () ->
          let start = Sys.time () in while Sys.time () -. start < 0.5 do () done;
          check "holds" true);
      finish ()
  | "overrun" ->
      run "long module" (fun () ->
          let start = Sys.time () in while Sys.time () -. start < 1.5 do () done;
          check "holds" true);
      finish ()
  | "exited" -> run "outer" (fun () -> check "inner" false); exit 0
  | "escaped" -> run "outer" (fun () -> check "inner" false); failwith "escaped from the test"
  | "modules" ->
      run "first module" (fun () -> check "fails" false);
      finish ();
      run "second module" (fun () -> check "fails too" false);
      finish ()
  | "domains" ->
      run "spawning" (fun () ->
          Domain.join (Domain.spawn (fun () ->
              for _ = 1 to 1000 do check "counted" true done;
              check "named" false)));
      run "idle" (fun () -> ());
      finish ()
  | case -> failwith ("no such case: " ^ case)

let outcome case =
  let result = Process_run.run ~limit:(Process_run.processor 60.) ~description:case
      ~program:Sys.executable_name ~arguments:[case] () in
  (match result.status with Unix.WEXITED code -> code | _ -> -1), result.output

let () =
  if Array.length Sys.argv > 1 then child Sys.argv.(1)
  else (
    Unix.putenv "GRADED_TEST_VERBOSE" "1";
    run "an executable that checked nothing fails" (fun () ->
        let status, output = outcome "silent" in
        check_eq "status" ~show:string_of_int 2 status;
        check "the reason is reported"
          (Text.contains output "FAIL: a test ended without an assertion or a block"));
    run "a test module that checked nothing fails beside one that did" (fun () ->
        let status, output = outcome "empty module" in
        check_eq "status" ~show:string_of_int 2 status;
        check "the reason is reported" (Text.contains output "FAIL: a test ended without an assertion or a block"));
    run "each test module has the whole processor-time limit" (fun () ->
        Unix.putenv "GRADED_TEST_TIMEOUT" "1";
        let halves = outcome "two halves" and overrun = outcome "overrun" in
        Unix.putenv "GRADED_TEST_TIMEOUT" "";
        check_eq "two modules within the limit each pass" ~show:string_of_int 0 (fst halves);
        check_eq "one module beyond it is ended" ~show:string_of_int 3 (fst overrun);
        check "the block is named" (Text.contains (snd overrun) "FAIL: long module"));
    run "a failure is not hidden by exiting with success" (fun () ->
        let status, output = outcome "exited" in
        check_eq "status" ~show:string_of_int 2 status;
        check "the failure is named under its block" (Text.contains output "FAIL: outer: inner\n"));
    run "an exception ending the executable is reported beside the failures" (fun () ->
        let status, output = outcome "escaped" in
        check_eq "status" ~show:string_of_int 2 status;
        check "the failure is named" (Text.contains output "FAIL: outer: inner\n");
        check "the exception is reported" (Text.contains output "escaped from the test"));
    run "a test module after a failing one still runs" (fun () ->
        let status, output = outcome "modules" in
        check_eq "status" ~show:string_of_int 2 status;
        check "both failures are reported"
          (Text.contains output "FAIL: first module: fails\n" && Text.contains output "FAIL: second module: fails too\n");
        check "they are counted together" (Text.contains output "2 failure(s)"));
    run "assertions in a spawned domain count to the block that spawned it" (fun () ->
        let status, output = outcome "domains" in
        check_eq "status" ~show:string_of_int 2 status;
        check "every assertion is counted" (Text.contains output "1001 assertion(s) in 2 block(s)\n");
        check "the failure is named under the spawning block" (Text.contains output "FAIL: spawning: named\n");
        check "the block without assertions is named" (Text.contains output "no assertion ran in: idle\n");
        check "the spawning block is not" (not (Text.contains output "no assertion ran in: spawning")));
    finish ())
