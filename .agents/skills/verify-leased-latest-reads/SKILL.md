---
name: verify-leased-latest-reads
description: "PROPOSAL, not built (branch exp/leased-latest-reads). Model-check leased Latest reads for shaledb (TLA+, everystate): the writer leases a hot key to Worker isolates, a write to a leased key waits until the leases on it are over, the lease horizon survives restarts and seals, and no Latest read misses an acknowledged write. Use when designing or building leased reads in WriterServer/DbWriter, WriterClient.probe, or DbClient's Latest get path, and before changing the lease rules in this model."
---

# Verify: leased `Latest` reads (proposal)

This model describes a design that is not built: do-kit's leased reads (its RFD0004,
`ReadLeases` and `RelayReads` in `@leostera/do-kit/leased`) applied to the database's writer.
Today every `Latest` get asks the writer (`WriterClient.probe`), so a hot key costs its writer
one call per read. Under this design the writer's probe answer for key k carries a lease, a
promise that no write to k commits before it ends, and the isolate answers `Latest` gets of k
from memory until then.

## What is verified, in plain words

- **FreshReads**: a `Latest` read sees every write acknowledged before it started, and at least
  what any read that finished before it started returned, through any isolate. This is what
  `Latest` promises today. Harm if broken: a caller reads a value after the write that replaced
  it returned, for example a revoked key still accepted.
- **WriteWaitBounded**: while a write to k waits, no lease on k reaches past one lease length from
  when it started waiting. Harm if broken: writes to a hot key wait for ever behind renewed leases.

## The rules the model checks

1. A write to a leased key waits, outside the commit lock, until every lease on the key is over;
   it then commits and returns. While it waits, the writer grants no new lease on the key.
2. The holder measures its lease from when it sent the probe, never from when the reply arrived.
3. Before granting, the writer persists its lease horizon (how far its leases may reach) in
   SQLite; a restarted writer commits nothing until the horizon has passed.
4. A seal carries the horizon in the sealed manifest; a successor commits nothing until it has
   passed.

## Run it

```sh
node tools/formal-verification/src/verify.ts leased-latest-reads   # about 40 seconds
```

| Config | `Broken` | Expected |
| --- | --- | --- |
| `LeasedLatestReads.cfg` (a crash and restart) | `none` | pass (7,987,911 states) |
| `LeasedLatestReadsSeal.cfg` (a seal to a successor) | `none` | pass (5,322,655 states) |
| `LeasedLatestReads.cfg` | `grantWhileWaiting` (breaks rule 1's second half) | `WriteWaitBounded` |
| `LeasedLatestReadsFresh.cfg` | `snapshotWait` (waits only for leases granted before it arrived) | `FreshReads` |
| `LeasedLatestReads.cfg` | `receiptClock` (breaks rule 2) | `FreshReads` |
| `LeasedLatestReads.cfg` | `noHorizon` (breaks rule 3) | `FreshReads` |
| `LeasedLatestReadsSeal.cfg` | `sealIgnoresLeases` (breaks rule 4) | `FreshReads` |

Bounds: two isolates (symmetric), four ticks of time, a lease of two ticks, two writes, one crash
(or one seal). Time is exact in the model; clock-rate drift is what the holder's margin (do-kit
ends a lease 150 ms early on the holder and 150 ms late on the source) must cover, and is not
modeled.

## Read a result

everystate prints a failing run's shortest path itself: rerun it in the temp directory
`verify.ts` keeps, with `npx everystate -config run.cfg LeasedLatestReads.tla`. Each step names
the design's action: `Probe(r)` (the writer's answer and grant), `ReadReply(r)` (the isolate
returns and caches), `ReadStart(r)` (a get, from memory while the lease lasts), `WriteArrive`,
`WriteCommit`, `WriteAck`, `Crash`, `Restart`, `Seal`, `ReplyLost(r)`, `Tick`.

## Not covered

Relays (do-kit's tree of lease holders that keeps the source's load bounded with many isolates),
giving leases back early, which keys get leases (hot keys only, and not ones written in the last
few seconds), scans and transactions (they keep asking the writer), and the change feed.
