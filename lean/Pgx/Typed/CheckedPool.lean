module

public import Pgx.Typed.Catalog
public import Std.Async.Timer
public import Std.Sync.CancellationToken
public import Std.Sync.Channel

public section

namespace Pgx.Typed
open Std.Async

namespace CheckedPool

/-- Bound physical sessions, concurrent generated queries per session, and waiting
callers independently. Pipelined callbacks must not mutate raw session state or
run transactions. Every callback must await all work that uses its capability. -/
structure Config where
  size : Nat := 8
  maxInFlightPerConnection : Nat := 1
  maxWaiters : Nat := 1024
  acquireTimeoutMs : Nat := 15_000
  statementCacheCapacity : Nat := Pg.StatementCache.defaultCapacity
  deriving Repr, BEq, Inhabited

inductive Error where
  | invalidConfig (message : String)
  | closed
  | cancelled
  | acquireTimeout (timeoutMs : Nat)
  | waitQueueFull (limit : Nat)
  | connect (message : String)
  | attach (error : Pgx.Typed.Error)
  deriving Repr

instance : ToString Error where
  toString
    | .invalidConfig message => message
    | .closed => "checked connection pool is closed"
    | .cancelled => "checked connection acquisition was cancelled"
    | .acquireTimeout ms => s!"checked connection acquisition timed out after {ms} ms"
    | .waitQueueFull limit => s!"checked connection wait queue is full (limit {limit})"
    | .connect message => s!"checked connection failed: {message}"
    | .attach error => s!"checked connection attachment failed: {error}"

structure Stats where
  configuredSize : Nat
  connected : Nat
  active : Nat
  opening : Nat
  retiring : Nat
  queuedWaiters : Nat
  closing : Bool
  deriving Repr, BEq

private structure Slot (db : DatabaseDesc) where
  checked? : Option (CheckedConnection db) := none
  generation : Nat := 0
  active : Nat := 0
  retired : Bool := false
  /-- A last borrower validates the session, or a retained maintenance task owns it. -/
  maintenance : Bool := false
  deriving Inhabited

private structure Lease (db : DatabaseDesc) where
  index : Nat
  generation : Nat
  checked : CheckedConnection db

private structure Waiter (db : DatabaseDesc) where
  id : Nat
  completion : Std.CloseableChannel (Except Error (Lease db))

private structure State (db : DatabaseDesc) where
  slots : Array (Slot db)
  waiters : Std.Queue (Waiter db) := ∅
  waiterCount : Nat := 0
  nextId : Nat := 0
  closing : Bool := false
  tasks : Array (AsyncTask Unit) := #[]

end CheckedPool

/-- Session-scoped checked capabilities retain their catalog and prepared cache
for the lifetime of their physical connection. Replacement opens and attaches a
fresh session. A lease and any spawned work must not escape `withConnection`.
`close` drains callbacks and maintenance, so it must be called outside a lease. -/
structure CheckedPool (db : DatabaseDesc) where
  private config : CheckedPool.Config
  private connectConfig : Pg.ConnectConfig
  private onNotice : Pg.Protocol.ErrorFields → IO Unit
  private state : Std.Mutex (CheckedPool.State db)
  private closeDone : IO.Promise Unit

namespace CheckedPool

private def closeOne (checked : CheckedConnection db) : Async Unit := do
  try checked.raw.close catch _ => pure ()

private def openOne (db : DatabaseDesc) (config : Pg.ConnectConfig)
    (poolConfig : Config) (onNotice : Pg.Protocol.ErrorFields → IO Unit) :
    Async (Except Error (CheckedConnection db)) := do
  let raw ← try Pg.connect config onNotice poolConfig.statementCacheCapacity
    catch error => return .error (.connect (toString error))
  let attached ← try attach db raw
    catch error =>
      try raw.close catch _ => pure ()
      return .error (.connect (toString error))
  match attached with
  | .ok checked => return .ok checked
  | .error error =>
      try raw.close catch _ => pure ()
      return .error (.attach error)

private def completeWaiter (waiter : Waiter db) (result : Except Error (Lease db)) : IO Unit := do
  discard <| waiter.completion.trySend result

private def finishClose (pool : CheckedPool db) : IO Unit := do
  let done ← pool.state.atomically do
    let st ← get
    return st.closing && st.slots.all (fun slot =>
      slot.active == 0 && slot.checked?.isNone && !slot.maintenance)
  if done then pool.closeDone.resolve ()

/-- Assign tickets in FIFO order while a healthy session has query capacity.
The checked wrapper is shared, so all preparations use one session-local cache. -/
private def serveWaiters (pool : CheckedPool db) : IO Unit := do
  let deliveries ← pool.state.atomically do
    let mut st ← get
    let mut deliveries := #[]
    while !st.closing && !st.waiters.isEmpty do
      let some index := st.slots.findIdx? (fun slot =>
        slot.checked?.isSome && !slot.retired && !slot.maintenance &&
          slot.active < pool.config.maxInFlightPerConnection) | break
      let some slot := st.slots[index]? | break
      let some checked := slot.checked? | break
      let some (waiter, rest) := st.waiters.dequeue? | break
      st := { st with
        waiters := rest, waiterCount := st.waiterCount - 1
        slots := st.slots.set! index { slot with active := slot.active + 1 } }
      deliveries := deliveries.push (waiter, { index, generation := slot.generation, checked : Lease db })
    set st
    return deliveries
  for (waiter, lease) in deliveries do completeWaiter waiter (.ok lease)

/-- This task owns a whole retired slot until close and reattachment finish.
A failed opening fails the waiting cohort instead of leaving it stranded. -/
private def maintain (pool : CheckedPool db) (index : Nat)
    (previous? : Option (CheckedConnection db)) : Async Unit := do
  if let some previous := previous? then closeOne previous
  let reopen ← pool.state.atomically do return !(← get).closing
  let opened ← if reopen then openOne db pool.connectConfig pool.config pool.onNotice
    else pure (.error .closed)
  let (drop, failed) ← pool.state.atomically do
    let mut st ← get
    let some slot := st.slots[index]? | return (opened.toOption, #[])
    if st.closing then
      -- A newly opened connection remains owned by this maintenance task
      -- until its close completes. `close` must not observe a drained slot yet.
      st := { st with slots := st.slots.set! index { slot with checked? := none, maintenance := opened.isOk, retired := true } }
      set st
      return (opened.toOption, #[])
    match opened with
    | .ok checked =>
        set { st with slots := st.slots.set! index {
          checked? := some checked, generation := slot.generation + 1 } }
    | .error error =>
        let slots := st.slots.set! index { slot with checked? := none, maintenance := false, retired := true }
        set { st with slots, waiters := ∅, waiterCount := 0 }
        return (none, st.waiters.toArray.map (fun waiter => (waiter, error)))
    return (none, #[])
  for (waiter, error) in failed do completeWaiter waiter (.error error)
  if let some checked := drop then
    closeOne checked
    pool.state.atomically do
      modify fun st => { st with slots := st.slots.modify index fun slot =>
        { slot with maintenance := false } }
  serveWaiters pool
  finishClose pool

/-- Reserve maintenance under the state lock. An unresolved start gate keeps
`Async.toIO`'s synchronous prefix away from pool state until after registration.
Promise resolution and all waiter delivery happen after releasing the lock. -/
private def ensureMaintenance (pool : CheckedPool db) : IO Unit := do
  let starts ← pool.state.atomically do
    let mut st ← get
    let mut tasks ← st.tasks.filterM fun task => return !(← IO.hasFinished task)
    let mut starts := #[]
    for index in [:st.slots.size] do
      let slot := st.slots[index]!
      if slot.active == 0 && !slot.maintenance &&
          ((slot.retired && slot.checked?.isSome) || (!st.closing && slot.checked?.isNone) ||
            (st.closing && slot.checked?.isSome)) then
        st := { st with slots := st.slots.set! index { slot with maintenance := true, retired := true } }
        let start ← IO.Promise.new
        let task ← Async.toIO do
          discard <| await start
          maintain pool index slot.checked?
        tasks := tasks.push task
        starts := starts.push start
    set { st with tasks }
    return starts
  for start in starts do start.resolve ()

private def withdraw (pool : CheckedPool db) (id : Nat) : IO Bool :=
  pool.state.atomically do
    let st ← get
    let found := st.waiters.dList.any (·.id == id) || st.waiters.eList.any (·.id == id)
    if found then
      let keep := fun waiter : Waiter db => waiter.id != id
      let waiters := { dList := st.waiters.dList.filter keep, eList := st.waiters.eList.filter keep }
      set { st with waiterCount := st.waiterCount - 1, waiters }
    return found

private inductive Acquisition (db : DatabaseDesc) where
  | ready (lease : Lease db)
  | wait (waiter : Waiter db)
  | error (error : Error)

private def beginAcquire (pool : CheckedPool db) : IO (Acquisition db) :=
  pool.state.atomically do
    let st ← get
    if st.closing then return .error .closed
    if st.waiters.isEmpty then
      if let some index := st.slots.findIdx? (fun slot =>
          slot.checked?.isSome && !slot.retired && !slot.maintenance &&
            slot.active < pool.config.maxInFlightPerConnection) then
        let some slot := st.slots[index]? | return .error (.connect "missing slot")
        let some checked := slot.checked? | return .error (.connect "missing checked session")
        set { st with slots := st.slots.set! index { slot with active := slot.active + 1 } }
        return .ready { index, generation := slot.generation, checked }
    if st.waiterCount >= pool.config.maxWaiters then
      return .error (.waitQueueFull pool.config.maxWaiters)
    let waiter : Waiter db := { id := st.nextId, completion := ← Std.CloseableChannel.new (some 1) }
    set { st with nextId := st.nextId + 1, waiters := st.waiters.enqueue waiter, waiterCount := st.waiterCount + 1 }
    return .wait waiter

private inductive WaitOutcome (db : DatabaseDesc) where
  | completed (result : Except Error (Lease db))
  | timeout
  | cancelled

private def awaitTicket (waiter : Waiter db) : Async (Except Error (Lease db)) := do
  return (← await (← waiter.completion.recv)).getD (.error .cancelled)

/-- Lean's standard token resolves consumers while holding its state mutex.
Forward through an asynchronously scheduled bridge before selector cleanup or
user code can run. Registration also resolves an already-cancelled token only
after releasing that mutex. This accepts ordinary `CancellationToken.cancel`. -/
private def cancellationSelector (token : Std.CancellationToken) : Selector Unit := {
  tryFn := do return if ← token.isCancelled then some () else none
  registerFn := fun waiter => do
    let bridge ← IO.Promise.new
    let ready ← token.state.atomically do
      let st ← get
      if st.reason.isSome then return true
      set { st with consumers := st.consumers.enqueue (.select (waiter.withPromise bridge)) }
      return false
    if ready then
      waiter.race (pure ()) (fun promise => promise.resolve (.ok ()))
    else
      BaseIO.chainTask bridge.result? (sync := false) fun
        | some result => waiter.promise.resolve result
        | none => pure ()
  unregisterFn := do
    token.state.atomically do
      let st ← get
      let consumers ← st.consumers.filterM fun
        | .normal _ => return true
        | .select waiter => return !(← waiter.checkFinished)
      set { st with consumers }
}

private def waitTicket (pool : CheckedPool db) (waiter : Waiter db)
    (cancel? : Option Std.CancellationToken) (deadline? : Option Nat) :
    Async (Except Error (Lease db)) := do
  try
    let mut cases := #[.case waiter.completion.recvSelector fun result =>
      pure (WaitOutcome.completed (result.getD (.error .cancelled)))]
    if let some deadline := deadline? then
      let remaining := deadline - (← IO.monoMsNow)
      let sleep ← Sleep.mk (Std.Time.Millisecond.Offset.ofNat remaining)
      cases := cases.push (.case sleep.selector fun _ => pure .timeout)
    if let some cancel := cancel? then
      cases := cases.push (.case (cancellationSelector cancel) fun _ => pure .cancelled)
    match ← Selectable.one cases with
    | .completed result => return result
    | .timeout =>
        if ← withdraw pool waiter.id then return .error (.acquireTimeout pool.config.acquireTimeoutMs)
        return ← awaitTicket waiter
    | .cancelled =>
        if ← withdraw pool waiter.id then return .error .cancelled
        return ← awaitTicket waiter
  catch _ =>
    if ← withdraw pool waiter.id then return .error .cancelled
    return ← awaitTicket waiter

private def cancelled (cancel? : Option Std.CancellationToken) : BaseIO Bool :=
  match cancel? with
  | none => pure false
  | some cancel => cancel.isCancelled

private def snapshot (checked : CheckedConnection db) :
    Async (Except Pg.Error (Option Pg.Protocol.TxStatus)) := do
  try checked.raw.transactionStatusSnapshot
  catch error => return .error (.transport (toString error))

private def validateIdle (checked : CheckedConnection db) (allowRollback : Bool) : Async Bool := do
  match ← snapshot checked with
  | .ok (some .idle) => return true
  | .ok (some .inTransaction) | .ok (some .failed) =>
      if !allowRollback then return false
      match ← checked.raw.exec "ROLLBACK" with
      | .error _ => return false
      | .ok _ => return (← snapshot checked).toOption.join == some .idle
  | _ => return false

private def release (pool : CheckedPool db) (lease : Lease db) (discardSession : Bool) : Async Unit := do
  let status ← snapshot lease.checked
  let validate ← pool.state.atomically do
    let st ← get
    let some slot := st.slots[lease.index]? | return false
    if slot.generation != lease.generation || slot.active == 0 then return false
    let retired := slot.retired || discardSession || !status.isOk || st.closing
    let last := slot.active == 1
    set { st with slots := st.slots.set! lease.index { slot with active := slot.active - 1, retired, maintenance := last && !retired } }
    return last && !retired
  if validate then
    let healthy ← try validateIdle lease.checked (pool.config.maxInFlightPerConnection == 1)
      catch _ => pure false
    pool.state.atomically do
      modify fun st => { st with slots := st.slots.modify lease.index fun slot =>
        { slot with maintenance := false, retired := !healthy || st.closing } }
  ensureMaintenance pool
  serveWaiters pool
  finishClose pool

/-- Open and attach every session before returning. Startup is all-or-nothing. -/
def connect (db : DatabaseDesc) (config : Pg.ConnectConfig) (poolConfig : Config := {})
    (onNotice : Pg.Protocol.ErrorFields → IO Unit := fun _ => pure ()) :
    Async (Except Error (CheckedPool db)) := do
  if poolConfig.size == 0 || poolConfig.maxInFlightPerConnection == 0 then
    return .error (.invalidConfig "size and maxInFlightPerConnection must be positive")
  let mut tasks := #[]
  for _ in [:poolConfig.size] do
    tasks := tasks.push (← Async.toIO (openOne db config poolConfig onNotice))
  let mut sessions := #[]
  let mut failure? := none
  for task in tasks do
    match ← Async.ofAsyncTask task with
    | .ok checked => sessions := sessions.push checked
    | .error error => if failure?.isNone then failure? := some error
  if let some error := failure? then
    for checked in sessions do closeOne checked
    return .error error
  return .ok {
    config := poolConfig, connectConfig := config, onNotice
    state := ← Std.Mutex.new { slots := sessions.map fun checked => { checked? := some checked } }
    closeDone := ← IO.Promise.new }

def connectUri (db : DatabaseDesc) (uri : String) (config : Config := {})
    (onNotice : Pg.Protocol.ErrorFields → IO Unit := fun _ => pure ()) :
    Async (Except Error (CheckedPool db)) := do
  match Pg.ConnectConfig.parseUri uri with
  | .error error => return .error (.connect error)
  | .ok parsed => return ← connect db parsed config onNotice

/-- Lease a checked session. Health is checked even when an action returns an
`Except.error` as a value. Cancellation/timeout applies to acquisition only. A
running callback retains its lease until completion and observes its own token. -/
def withConnection (pool : CheckedPool db)
    (action : CheckedConnection db → Async α)
    (cancel? : Option Std.CancellationToken := none) : Async (Except Error α) := do
  let deadline? ← if pool.config.acquireTimeoutMs == 0 then pure none
    else pure (some ((← IO.monoMsNow) + pool.config.acquireTimeoutMs))
  for _ in [:pool.config.size + 1] do
    if ← cancelled cancel? then return .error .cancelled
    if let some deadline := deadline? then
      if (← IO.monoMsNow) >= deadline then
        return .error (.acquireTimeout pool.config.acquireTimeoutMs)
    let decision ← beginAcquire pool
    ensureMaintenance pool
    let acquired ← match decision with
      | .ready lease => pure (.ok lease)
      | .wait waiter => waitTicket pool waiter cancel? deadline?
      | .error error => pure (.error error)
    let lease ← match acquired with
      | .error error => return .error error
      | .ok lease => pure lease
    if ← cancelled cancel? then
      release pool lease false
      return .error .cancelled
    -- Detect an idle peer close before exposing its checked capability. Busy
    -- sessions are valid when another pipelined borrower owns pending work.
    if !(← snapshot lease.checked).isOk then
      release pool lease true
      continue
    let result : Except IO.Error α ← try pure (.ok (← action lease.checked))
      catch error => pure (.error error)
    release pool lease !result.isOk
    match result with
    | .ok value => return .ok value
    | .error error => throw error
  return .error (.connect "sessions repeatedly became unusable during acquisition")

/-- Idempotent graceful drain. Reject queued/new callers, then join callbacks,
physical closes, and every retained replacement task. Never call inside a lease. -/
def close (pool : CheckedPool db) : Async Unit := do
  let waiters ← pool.state.atomically do
    let st ← get
    set { st with closing := true, waiters := ∅, waiterCount := 0 }
    return st.waiters.toArray
  for waiter in waiters do completeWaiter waiter (.error .closed)
  ensureMaintenance pool
  finishClose pool
  discard <| await pool.closeDone
  let tasks ← pool.state.atomically do return (← get).tasks
  for task in tasks do discard <| Async.ofAsyncTask task

def stats (pool : CheckedPool db) : IO Stats :=
  pool.state.atomically do
    let st ← get
    return {
      configuredSize := pool.config.size
      connected := st.slots.countP (·.checked?.isSome)
      active := st.slots.foldl (fun n slot => n + slot.active) 0
      opening := st.slots.countP (·.maintenance)
      retiring := st.slots.countP (·.retired)
      queuedWaiters := st.waiterCount
      closing := st.closing }

end CheckedPool
end Pgx.Typed
