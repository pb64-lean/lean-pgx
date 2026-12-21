# Checked connection pool

`Pgx.Typed.CheckedPool db` owns a bounded number of physical PostgreSQL sessions.
Each session is attached to `db` once and retains its checked capability and
prepared statement cache until it is retired. A replacement session receives a
fresh attachment and cache.

Import `Pgx.Typed.CheckedPool` and add
`@lean-pgx//lean/Pgx/Typed:checked_pool` to the consumer's Bazel dependencies.
This is a separate target from `:pg_typed`.

```lean
import Pgx.Typed.CheckedPool
import AppDb

open Std.Async Pgx.Typed

def findUser (uri : String) (id : Int64) :
    Async (Except CheckedPool.Error
      (Except Pgx.Typed.Error (Option AppDb.Queries.GetUser.Row))) := do
  let pool ← match ← CheckedPool.connectUri AppDb.database uri { size := 4 } with
    | .error error => return .error error
    | .ok pool => pure pool
  try
    pool.withConnection fun checked => AppDb.Queries.GetUser.run checked { id }
  finally
    pool.close
```

Keep the pool for the application's lifetime. The example closes it only to
show ownership. `connect db config options` accepts a parsed `Pg.ConnectConfig`.
Both constructors return `Async (Except CheckedPool.Error (CheckedPool db))`,
open and attach every configured session before returning, and close successful
siblings if any opening or attachment fails. Errors implement `ToString`.

## Capacity and acquisition

Use `CheckedPool.Config` to set pool size, per-session concurrency and wait limits.

| Field | Default | Meaning |
| --- | --- | --- |
| `size` | 8 | Physical sessions, including sessions being replaced |
| `maxInFlightPerConnection` | 1 | Concurrent callbacks per physical session |
| `maxWaiters` | 1024 | Maximum queued acquisitions |
| `acquireTimeoutMs` | 15000 | Overall acquisition budget, with zero disabling it |
| `statementCacheCapacity` | `Pg.StatementCache.defaultCapacity` | Prepared cache capacity per session |

The session count and per-session concurrency must be positive. Saturated
acquisitions queue in FIFO order. A full queue returns `Error.waitQueueFull`.
Setting `maxWaiters := 0` disables waiting. Cancelled and timed-out entries are
removed without consuming capacity or blocking later callers.

```lean
pool.withConnection
  (fun checked => AppDb.Queries.GetUser.run checked { id := 1 })
  (some cancellationToken)
```

`withConnection` is polymorphic in its callback result. Its outer `Except`
reports acquisition errors. An `Except` returned by the application remains an
ordinary callback value. Callback exceptions are rethrown after safe release.

The optional token is an ordinary `Std.CancellationToken`, including ordinary
`token.cancel`. Cancellation is event driven. The pool defers cancellation
delivery outside the token's mutex and removes registrations after acquisition
finishes. The timeout uses one monotonic deadline across queued waits and
dead-session retries. Cancellation and timeout apply to acquiring a lease only.
A running callback retains its lease until completion and must observe its own
cancellation policy.

## Reuse and recovery

The pool checks transport health before exposing a checked capability and after
every callback, regardless of whether its result is an `Except.error`. A dead
session or thrown callback retires the session. A healthy callback returning an
application validation error retains it. An exclusive callback that leaves an
open or failed transaction is rolled back before reuse. Rollback failure causes
retirement.

A retired session accepts no new borrowers. Existing pipelined borrowers keep
ownership until all return, then the pool closes and replaces it. Opening and
attachment failures fail the current waiting cohort. Later acquisition can
trigger another replacement attempt. A request never retries its callback, so a
failed write is not silently replayed.

`maxInFlightPerConnection > 1` enables bounded async pipelining on one physical
session. For four method-affine connections, create four pools with `size := 1`
and choose a separate in-flight bound for each. Pipelined callbacks must use
independent generated queries, must await every operation they start, and must
not begin transactions or mutate session settings, prepared statements, or
checked schemas. A non-idle session after the last pipelined borrower returns
is retired to avoid affecting unrelated work.

A checked capability or `checked.raw` must never escape its callback. Do not
close the raw connection or submit detached work. The health checks protect
against observed stale sessions. They cannot prevent the peer from disconnecting
immediately after a check or repair application misuse of shared session state.

## Shutdown and observation

`pool.close : Async Unit` is idempotent. It rejects new and queued acquisitions,
waits for callbacks to finish, and joins physical closes and retained
replacement tasks. Call it after stopping admission to the application and
outside a leased callback. It does not forcibly interrupt a running callback.

`pool.stats : IO CheckedPool.Stats` reports configured size, connected sessions,
active callbacks, maintenance slots (`opening`), retiring slots, queue size, and
whether shutdown has started. Observing these values does not reserve a slot.

The live regression targets use private PostgreSQL clusters and cover eager
startup and rollback, healthy checked-cache reuse, three-way single-session
pipelining, FIFO and queue bounds, acquisition timeout, standard cancellation
and registration cleanup, returned errors and thrown exceptions, externally
closed sessions, backend termination, replacement, and graceful drain.

```sh
bazel test //examples/quickstart:checked_pool_test \
  //examples/quickstart:checked_pool_test_pg17 --lockfile_mode=error
```
