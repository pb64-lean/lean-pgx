import Pgx.Cli
import Pgx.Typed.CheckedPool
import QuickstartDb

open Std.Async Pgx.Typed

private def check (condition : Bool) (message : String) : Async Unit :=
  unless condition do throw (IO.userError message)

private def poolOk (result : Except CheckedPool.Error α) : Async α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"pool: {error}")

private def typedOk (result : Except Pgx.Typed.Error α) : Async α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"typed: {error}")

private def pgOk (result : Except Pg.Error α) : Async α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"postgres: {error}")

private def pid (checked : CheckedConnection db) : Async UInt32 := do
  let some key := checked.raw.cancelKey | throw (IO.userError "missing backend identity")
  return key.processId

private def query (checked : CheckedConnection QuickstartDb.database) : Async Unit := do
  let some row ← typedOk (← QuickstartDb.Queries.GetUser.run checked { id := 1 })
    | throw (IO.userError "missing generated query row")
  check (row.val.displayName == "Ada") "generated query decoded wrong row"

private def waitUntil (condition : IO Bool) : Async Unit := do
  for _ in [:400] do
    if ← condition then return
    Std.Async.sleep 5
  throw (IO.userError "test coordination timed out")

private def withPool (config : Pg.ConnectConfig) (options : CheckedPool.Config)
    (body : CheckedPool QuickstartDb.database → Async Unit) : Async Unit := do
  let pool ← poolOk (← CheckedPool.connect QuickstartDb.database config options)
  try body pool finally pool.close

private def basic (config : Pg.ConnectConfig) : Async Unit :=
  withPool config { size := 1 } fun pool => do
    let stats ← pool.stats
    check (stats.connected == 1 && stats.active == 0) "startup was not eager"
    let first ← poolOk (← pool.withConnection fun c => do query c; pid c)
    let second ← poolOk (← pool.withConnection fun c => do query c; pid c)
    check (first == second) "healthy checked session was not reused"
    let result ← pool.withConnection fun _ =>
      pure (Except.error (.encode "ordinary validation failure") : Except Pgx.Typed.Error Unit)
    check (result.toOption.any (fun value => !value.isOk)) "Except result was lost"
    let third ← poolOk (← pool.withConnection pid)
    check (third == first) "ordinary Except error unnecessarily retired a healthy session"
    let _ ← poolOk (← pool.withConnection fun c => do pgOk (← c.raw.exec "BEGIN"))
    let fourth ← poolOk (← pool.withConnection fun c => do query c; pid c)
    check (fourth == first) "exclusive borrower rollback did not preserve session"

private def pipelined (config : Pg.ConnectConfig) : Async Unit :=
  withPool config { size := 1, maxInFlightPerConnection := 3 } fun pool => do
    let entered ← Std.Mutex.new 0
    let gate ← IO.Promise.new
    let task := pool.withConnection fun c => do
      entered.atomically (modify (· + 1))
      discard <| await gate
      query c
      pid c
    let mut jobs := #[]
    try
      for _ in [:3] do jobs := jobs.push (← Async.toIO task)
      waitUntil (entered.atomically (return (← get) == 3))
      let stats ← pool.stats
      check (stats.active == 3 && stats.connected == 1) "single-session pipelining was serialized"
      gate.resolve ()
      let mut pids := #[]
      for job in jobs do pids := pids.push (← poolOk (← Async.ofAsyncTask job))
      check (pids.all (· == pids[0]!)) "pipelined borrowers used different sessions"
    finally
      gate.resolve ()
      for job in jobs do discard <| Async.ofAsyncTask job

private def fifoAndDrain (config : Pg.ConnectConfig) : Async Unit :=
  withPool config { size := 1, maxWaiters := 3 } fun pool => do
    let gate ← IO.Promise.new
    let started ← IO.mkRef false
    let first ← Async.toIO <| pool.withConnection fun _ => do
      started.set true
      discard <| await gate
    let order ← IO.mkRef (#[] : Array Nat)
    let mut waiters := #[]
    try
      waitUntil started.get
      for id in [1:4] do
        waiters := waiters.push (← Async.toIO <| pool.withConnection fun _ => order.modify (·.push id))
        waitUntil (return (← pool.stats).queuedWaiters == id)
      waitUntil (return (← pool.stats).queuedWaiters == 3)
      let full ← pool.withConnection fun _ => pure ()
      check (match full with | .error (.waitQueueFull 3) => true | _ => false) "queue bound failed"
      gate.resolve ()
      discard <| poolOk (← Async.ofAsyncTask first)
      for waiter in waiters do discard <| poolOk (← Async.ofAsyncTask waiter)
      check ((← order.get) == #[1, 2, 3]) "FIFO ordering failed"
    finally
      gate.resolve ()
      discard <| Async.ofAsyncTask first
      for waiter in waiters do discard <| Async.ofAsyncTask waiter

private def retirementWithBorrowers (config : Pg.ConnectConfig) : Async Unit :=
  withPool config { size := 1, maxInFlightPerConnection := 3 } fun pool => do
    let before ← poolOk (← pool.withConnection pid)
    let gate ← IO.Promise.new
    let holding := pool.withConnection fun _ => discard <| await gate
    let first ← Async.toIO holding
    let second ← Async.toIO holding
    try
      waitUntil (return (← pool.stats).active == 2)
      let thrown ← try
          discard <| pool.withConnection fun _ => (throw (IO.userError "retire shared slot") : Async Unit)
          pure false
        catch _ => pure true
      check thrown "pipelined callback exception was swallowed"
      let current ← pool.stats
      check (current.active == 2 && current.retiring == 1 && current.opening == 0)
        "replacement began before existing borrowers drained"
      let waiting ← Async.toIO <| pool.withConnection fun c => do query c; pid c
      waitUntil (return (← pool.stats).queuedWaiters == 1)
      check (!(← IO.hasFinished waiting)) "retired session admitted another borrower"
      gate.resolve ()
      discard <| poolOk (← Async.ofAsyncTask first)
      discard <| poolOk (← Async.ofAsyncTask second)
      let after ← poolOk (← Async.ofAsyncTask waiting)
      check (after != before) "retired pipelined session was not replaced"
    finally
      gate.resolve ()
      discard <| Async.ofAsyncTask first
      discard <| Async.ofAsyncTask second

private def timeoutAndCancellation (config : Pg.ConnectConfig) : Async Unit :=
  withPool config { size := 1, acquireTimeoutMs := 30 } fun pool => do
    let gate ← IO.Promise.new
    let first ← Async.toIO <| pool.withConnection fun _ => discard <| await gate
    try
      waitUntil (return (← pool.stats).active == 1)
      let called ← IO.mkRef false
      let timed ← pool.withConnection fun _ => called.set true
      check (match timed with | .error (.acquireTimeout 30) => true | _ => false) "acquire timeout failed"
      check (!(← called.get) && (← pool.stats).queuedWaiters == 0) "timed-out waiter retained admission"
      let token ← Std.CancellationToken.new
      let cancelled ← Async.toIO <| pool.withConnection (fun _ => called.set true) (some token)
      waitUntil (return (← pool.stats).queuedWaiters == 1)
      token.cancel
      let result ← Async.ofAsyncTask cancelled
      check (match result with | .error .cancelled => true | _ => false) "queued cancellation failed"
      check (!(← called.get) && (← pool.stats).queuedWaiters == 0) "cancelled waiter retained admission"
      let already ← pool.withConnection (fun _ => called.set true) (some token)
      check (match already with | .error .cancelled => true | _ => false) "pre-cancelled acquisition admitted"
      let neverCancelled ← Std.CancellationToken.new
      let timedAgain ← pool.withConnection (fun _ => called.set true) (some neverCancelled)
      check (match timedAgain with | .error (.acquireTimeout 30) => true | _ => false) "token acquisition timeout failed"
      check (← neverCancelled.state.atomically (return (← get).consumers.isEmpty))
        "timed-out acquisition retained cancellation bridge"
    finally
      gate.resolve ()
      discard <| Async.ofAsyncTask first

private def cancellationHandoffs (config : Pg.ConnectConfig) : Async Unit :=
  withPool config { size := 1, acquireTimeoutMs := 5_000 } fun pool => do
    let neverCancelled ← Std.CancellationToken.new
    for attempt in [:32] do
      let gate ← IO.Promise.new
      let first ← Async.toIO <| pool.withConnection fun _ => discard <| await gate
      try
        waitUntil (return (← pool.stats).active == 1)
        let token ← if attempt % 2 == 0 then Std.CancellationToken.new else pure neverCancelled
        let called ← IO.mkRef false
        let waiting ← Async.toIO <| pool.withConnection (fun _ => called.set true) (some token)
        waitUntil (return (← pool.stats).queuedWaiters == 1)
        waitUntil (token.state.atomically (return !(← get).consumers.isEmpty))
        if attempt % 2 == 0 then token.cancel else gate.resolve ()
        let result ← Async.ofAsyncTask waiting
        if attempt % 2 == 0 then
          check (match result with | .error .cancelled => true | _ => false)
            "ordinary cancellation failed during a registered wait"
          check (!(← called.get)) "cancelled callback ran"
        else
          discard <| poolOk result
          check (← called.get) "granted callback did not run"
        check (← token.state.atomically (return (← get).consumers.isEmpty))
          "completed acquisition retained cancellation bridge"
      finally
        gate.resolve ()
        discard <| Async.ofAsyncTask first

private def recovery (config : Pg.ConnectConfig) : Async Unit :=
  withPool config { size := 1 } fun pool => do
    let before ← poolOk (← pool.withConnection pid)
    let result ← pool.withConnection fun c => do
      c.raw.close
      return (Except.error (.postgres .closed) : Except Pgx.Typed.Error Unit)
    check (result.toOption.any (fun value => !value.isOk)) "returned Except failure was discarded"
    let next ← poolOk (← pool.withConnection fun c => do query c; pid c)
    check (before != next) "returned Except dead-session failure was not replaced"
    let raw ← poolOk (← pool.withConnection fun c => pure c.raw)
    -- Deliberately simulate external lifecycle misuse to test stale checkout.
    raw.close
    let calls ← IO.mkRef 0
    let next2 ← poolOk (← pool.withConnection fun c => do
      calls.modify (· + 1)
      query c
      pid c)
    check (next2 != next && (← calls.get) == 1) "stale session reached callback"
    let thrown ← try
        discard <| pool.withConnection fun _ => (throw (IO.userError "callback failure") : Async Unit)
        pure false
      catch _ => pure true
    check thrown "callback exception was swallowed"
    let next3 ← poolOk (← pool.withConnection fun c => do query c; pid c)
    check (next3 != next2) "exceptional callback session was not retired"
    let raw ← poolOk (← pool.withConnection fun c => pure c.raw)
    -- Exercise a real backend death, in addition to explicit client closure.
    let admin ← Pg.connect config
    try
      discard <| pgOk (← admin.query s!"SELECT pg_terminate_backend({next3})")
      -- Wait for actual EOF instead of relying on a scheduling delay.
      let mut closed := false
      for _ in [:400] do
        if !(← raw.transactionStatusSnapshot).isOk then
          closed := true
          break
        Std.Async.sleep 5
      check closed "terminated backend EOF was not observed"
      let next4 ← poolOk (← pool.withConnection fun c => do
        query c
        pid c)
      check (next4 != next3) "terminated backend was reused"
    finally admin.close

private def drain (config : Pg.ConnectConfig) : Async Unit := do
  let pool ← poolOk (← CheckedPool.connect QuickstartDb.database config { size := 1 })
  let gate ← IO.Promise.new
  let first ← Async.toIO <| pool.withConnection fun _ => discard <| await gate
  try
    waitUntil (return (← pool.stats).active == 1)
    let queued ← Async.toIO <| pool.withConnection fun _ => pure ()
    waitUntil (return (← pool.stats).queuedWaiters == 1)
    let closing ← Async.toIO pool.close
    waitUntil (return (← pool.stats).closing)
    let rejected ← Async.ofAsyncTask queued
    check (match rejected with | .error .closed => true | _ => false) "close did not reject queued caller"
    let newCaller ← pool.withConnection fun _ => pure ()
    check (match newCaller with | .error .closed => true | _ => false) "close admitted new caller"
    check (!(← IO.hasFinished closing)) "close returned before callback drained"
    gate.resolve ()
    discard <| poolOk (← Async.ofAsyncTask first)
    discard <| Async.ofAsyncTask closing
    let final ← pool.stats
    check (final.connected == 0 && final.active == 0 && final.opening == 0) "close retained resources"
    pool.close
  finally
    gate.resolve ()
    discard <| Async.ofAsyncTask first
    pool.close

private def startupFailure (config : Pg.ConnectConfig) : Async Unit := do
  let bad := { QuickstartDb.database with serverMajors := #[1] }
  let result ← CheckedPool.connect bad config { size := 2 }
  match result with
  | .error (.attach _) => pure ()
  | .error error => throw (IO.userError s!"unexpected startup error {error}")
  | .ok pool => pool.close; throw (IO.userError "invalid schema contract was accepted")
  let invalid ← CheckedPool.connect QuickstartDb.database config { size := 0 }
  check (match invalid with | .error (.invalidConfig _) => true | _ => false) "invalid size was accepted"
  -- Exercise an eager connection burst through the private socat listener.
  withPool config { size := 16 } fun pool => do
    let stats ← pool.stats
    check (stats.connected == 16 && stats.active == 0 && stats.opening == 0)
      "concurrent eager startup did not attach every session"

private def parse : List String → String → Array String → Except String (String × Array String)
  | [], url, paths => .ok (url, paths)
  | "--url" :: url :: rest, _, paths => parse rest url paths
  | "--migration" :: path :: rest, url, paths => parse rest url (paths.push path)
  | _, _, _ => .error "expected --url URL --migration PATH ..."

private def run (args : List String) : Async Unit := do
  let (url, paths) ← IO.ofExcept (parse args "" #[])
  let config ← Pgx.Cli.readConfig url
  Pgx.Cli.withConnection config fun raw => do
    if let .error error ← Pgx.Cli.replayMigrations raw paths then throw (IO.userError error)
    discard <| pgOk (← raw.exec "INSERT INTO app.users(email,display_name) VALUES ('ada@example.com','Ada')")
  startupFailure config
  basic config
  pipelined config
  retirementWithBorrowers config
  fifoAndDrain config
  timeoutAndCancellation config
  cancellationHandoffs config
  recovery config
  drain config
  IO.println "PASS checked pool startup, reuse, pipeline, FIFO, bounds, timeout, cancellation, recovery, drain"

def main (args : List String) : IO UInt32 := do
  try
    (run args).block
    return 0
  catch error =>
    IO.eprintln s!"FAIL checked pool: {error}"
    return 1
