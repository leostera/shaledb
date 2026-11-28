-------------------------- MODULE LeasedLatestReads --------------------------
(***************************************************************************)
(* PROPOSAL (not built): `Latest` point reads of a hot key served from a   *)
(* Worker isolate's memory under a lease from the database's writer, after *)
(* do-kit's leased reads (RFD0004, `ReadLeases`/`RelayReads`).             *)
(*                                                                         *)
(* Today every `Latest` get asks the writer (`WriterClient.probe`), so one *)
(* database's hot key costs its writer one call per read. Here the writer  *)
(* answers a probe of key k with a lease: a promise that no write to k     *)
(* commits before the lease ends. The isolate answers later `Latest` reads *)
(* of k from memory until then. A write to a leased key waits, outside the *)
(* commit lock, until every lease on it is over; while it waits, no new    *)
(* lease on k is granted, so it waits at most one lease length. Before it  *)
(* grants, the writer persists how far its leases may reach (the horizon), *)
(* and a restarted writer commits nothing until the horizon has passed. A  *)
(* seal hands the horizon to the successors (in the sealed manifest), and  *)
(* a successor commits nothing until it has passed.                        *)
(*                                                                         *)
(* One key, one writer at a time (the database's, then its successor's     *)
(* after a seal), readers in isolates. Time is a global tick; the writer   *)
(* and the isolates read it exactly, so a lease is measured by the holder  *)
(* from when it sent the probe (a delayed reply only shortens it). Clock    *)
(* rate drift is covered by the margin the holder subtracts, which this    *)
(* model leaves at 0. Replies may be delayed past any lease, or lost.       *)
(*                                                                         *)
(* Broken selects a deliberately broken variant (must fail):               *)
(*   "none"              the design                                        *)
(*   "grantWhileWaiting" leases are granted while a write to k waits       *)
(*   "snapshotWait"      a write waits for the leases granted before it    *)
(*                       arrived, and leases granted while it waits are    *)
(*                       ignored                                           *)
(*   "receiptClock"      the isolate measures its lease from the reply's   *)
(*                       arrival, not from when it sent the probe          *)
(*   "noHorizon"         a restarted writer forgets the leases it granted  *)
(*   "sealIgnoresLeases" a successor commits before the sealed writer's    *)
(*                       leases are over                                   *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Readers, MaxTime, LeaseTicks, MaxWrites, MaxCrashes, WithSeal, Broken

ASSUME Broken \in {"none", "grantWhileWaiting", "snapshotWait", "receiptClock", "noHorizon",
                   "sealIgnoresLeases"}
ASSUME LeaseTicks >= 1 /\ WithSeal \in BOOLEAN

Writers == {"source", "successor"}
NoCache == [ver |-> 0, until |-> 0]

VARIABLES
  now,        \* real time
  owner,      \* the writer that takes k's writes: "source", then "successor" after a seal
  up,         \* writer -> running (a crash loses its memory, not its SQLite)
  version,    \* the newest committed version of k (versions only grow; 0 is the initial value)
  leaseEnd,   \* writer -> the end of the latest lease it granted on k (memory)
  horizon,    \* writer -> how far its leases may reach (SQLite, written before a grant)
  holdUntil,  \* writer -> commits wait until this time (after a restart or a seal)
  wpc,        \* the write in flight: "none" | "waiting" | "committed"
  waitSince,  \* when the write in flight started waiting
  waitFor,    \* snapshotWait: the lease end the write captured when it arrived
  writes,     \* writes started
  acked,      \* the newest acknowledged version
  crashes,
  rpc,        \* reader -> "idle" | "asking" | "replied"
  sentAt,     \* reader -> when it sent its probe
  reply,      \* reader -> the reply in flight: [ver, leased]
  cache,      \* reader -> [ver, until]: the leased value and when its lease ends
  floor,      \* reader -> the newest version acknowledged or returned before its read started (ghost)
  maxReturned,\* the newest version any finished read returned (ghost)
  stale       \* some read returned a version older than its floor (ghost)

vars == <<now, owner, up, version, leaseEnd, horizon, holdUntil, wpc, waitSince, waitFor, writes,
          acked, crashes, rpc, sentAt, reply, cache, floor, maxReturned, stale>>
writerVars == <<owner, up, version, leaseEnd, horizon, holdUntil, wpc, waitSince, waitFor, writes,
                acked, crashes>>
readerVars == <<rpc, sentAt, reply, cache, floor, maxReturned, stale>>

Max(a, b) == IF a >= b THEN a ELSE b

Init ==
  /\ now = 0
  /\ owner = "source"
  /\ up = [w \in Writers |-> w = "source"]
  /\ version = 0
  /\ leaseEnd = [w \in Writers |-> 0]
  /\ horizon = [w \in Writers |-> 0]
  /\ holdUntil = [w \in Writers |-> 0]
  /\ wpc = "none" /\ waitSince = 0 /\ waitFor = 0 /\ writes = 0 /\ acked = 0 /\ crashes = 0
  /\ rpc = [r \in Readers |-> "idle"]
  /\ sentAt = [r \in Readers |-> 0]
  /\ reply = [r \in Readers |-> [ver |-> 0, leased |-> FALSE]]
  /\ cache = [r \in Readers |-> NoCache]
  /\ floor = [r \in Readers |-> 0]
  /\ maxReturned = 0 /\ stale = FALSE

Tick ==
  /\ now < MaxTime
  /\ now' = now + 1
  /\ UNCHANGED <<writerVars, readerVars>>

(* ----- Writes, at the owner ----- *)
\* A write to k arrives (DbWriter.write), and waits for the leases on k.
WriteArrive ==
  /\ wpc = "none" /\ writes < MaxWrites /\ up[owner]
  /\ wpc' = "waiting" /\ waitSince' = now /\ writes' = writes + 1
  /\ waitFor' = leaseEnd[owner]
  /\ UNCHANGED <<now, owner, up, version, leaseEnd, horizon, holdUntil, acked, crashes, readerVars>>

LeasesOver(w) ==
  IF Broken = "snapshotWait" THEN now >= waitFor ELSE now >= leaseEnd[w]

\* The commit (MemTable.commit under the commit lock), once no lease on k is alive.
WriteCommit ==
  /\ wpc = "waiting" /\ up[owner]
  /\ LeasesOver(owner)
  /\ now >= holdUntil[owner]
  /\ version' = version + 1
  /\ wpc' = "committed"
  /\ UNCHANGED <<now, owner, up, leaseEnd, horizon, holdUntil, waitSince, waitFor, writes, acked,
                 crashes, readerVars>>

\* The receipt reaches the caller.
WriteAck ==
  /\ wpc = "committed"
  /\ acked' = Max(acked, version)
  /\ wpc' = "none"
  /\ UNCHANGED <<now, owner, up, version, leaseEnd, horizon, holdUntil, waitSince, waitFor, writes,
                 crashes, readerVars>>

(* ----- The writer's lifecycle ----- *)
\* Eviction or a crash: memory is lost; SQLite (version, horizon) stays. A waiting write fails
\* (never acknowledged); a committed one stays committed, its receipt may be lost.
Crash ==
  /\ crashes < MaxCrashes /\ up[owner]
  /\ up' = [up EXCEPT ![owner] = FALSE]
  /\ leaseEnd' = [leaseEnd EXCEPT ![owner] = 0]
  /\ wpc' = IF wpc = "waiting" THEN "none" ELSE wpc
  /\ crashes' = crashes + 1
  /\ UNCHANGED <<now, owner, version, horizon, holdUntil, waitSince, waitFor, writes, acked,
                 readerVars>>

Restart ==
  /\ ~up[owner]
  /\ up' = [up EXCEPT ![owner] = TRUE]
  /\ holdUntil' = [holdUntil EXCEPT ![owner] =
                     IF Broken = "noHorizon" THEN @ ELSE Max(@, horizon[owner])]
  /\ UNCHANGED <<now, owner, version, leaseEnd, horizon, wpc, waitSince, waitFor, writes, acked,
                 crashes, readerVars>>

\* A split seals the database (DbWriter.seal under the commit lock): the successor takes k's
\* writes, holding them until the sealed writer's horizon, which the sealed manifest carries.
Seal ==
  /\ WithSeal /\ owner = "source" /\ up["source"] /\ wpc = "none"
  /\ owner' = "successor"
  /\ up' = [up EXCEPT !["successor"] = TRUE]
  /\ holdUntil' = [holdUntil EXCEPT !["successor"] =
                     IF Broken = "sealIgnoresLeases" THEN 0 ELSE horizon["source"]]
  /\ UNCHANGED <<now, version, leaseEnd, horizon, wpc, waitSince, waitFor, writes, acked, crashes,
                 readerVars>>

(* ----- Reads, in isolates ----- *)
\* A Latest get of k starts. With a live lease it answers from memory at once.
\* A read whose floor is `atLeast` returns version `ver`.
Finish(ver, atLeast) ==
  /\ stale' = (stale \/ ver < atLeast)
  /\ maxReturned' = Max(maxReturned, ver)

ReadStart(r) ==
  /\ rpc[r] = "idle"
  /\ IF now < cache[r].until
     THEN /\ Finish(cache[r].ver, Max(acked, maxReturned))
          /\ UNCHANGED <<rpc, sentAt, floor>>
     ELSE /\ rpc' = [rpc EXCEPT ![r] = "asking"]
          /\ sentAt' = [sentAt EXCEPT ![r] = now]
          /\ floor' = [floor EXCEPT ![r] = Max(acked, maxReturned)]
          /\ UNCHANGED <<maxReturned, stale>>
  /\ UNCHANGED <<now, writerVars, reply, cache>>

\* The owner answers the probe (one SQLite transaction), leasing k unless a write to k waits.
\* Before a grant it persists the horizon. A probe reaches the current owner: routing after a seal
\* is ShardSplit's model.
Probe(r) ==
  /\ rpc[r] = "asking"
  /\ LET w == owner IN
     /\ up[w]
     /\ LET grant == wpc # "waiting" \/ Broken \in {"grantWhileWaiting", "snapshotWait"}
            ends == now + LeaseTicks
        IN /\ reply' = [reply EXCEPT ![r] = [ver |-> version, leased |-> grant]]
           /\ leaseEnd' = IF grant THEN [leaseEnd EXCEPT ![w] = Max(@, ends)] ELSE leaseEnd
           /\ horizon' = IF grant THEN [horizon EXCEPT ![w] = Max(@, ends)] ELSE horizon
  /\ rpc' = [rpc EXCEPT ![r] = "replied"]
  /\ UNCHANGED <<now, owner, up, version, holdUntil, wpc, waitSince, waitFor, writes, acked,
                 crashes, sentAt, cache, floor, maxReturned, stale>>

\* The reply arrives, however late: the read returns its version and caches a leased one.
ReadReply(r) ==
  /\ rpc[r] = "replied"
  /\ Finish(reply[r].ver, floor[r])
  /\ cache' = IF reply[r].leased
              THEN [cache EXCEPT ![r] =
                      [ver |-> reply[r].ver,
                       until |-> (IF Broken = "receiptClock" THEN now ELSE sentAt[r]) + LeaseTicks]]
              ELSE cache
  /\ rpc' = [rpc EXCEPT ![r] = "idle"]
  /\ UNCHANGED <<now, writerVars, sentAt, reply, floor>>

\* The probe or its reply is lost; the read asks again.
ReplyLost(r) ==
  /\ rpc[r] \in {"asking", "replied"}
  /\ rpc' = [rpc EXCEPT ![r] = "asking"]
  /\ sentAt' = [sentAt EXCEPT ![r] = now]
  /\ UNCHANGED <<now, writerVars, reply, cache, floor, maxReturned, stale>>

Next ==
  \/ Tick
  \/ WriteArrive \/ WriteCommit \/ WriteAck
  \/ Crash \/ Restart \/ Seal
  \/ \E r \in Readers : ReadStart(r) \/ Probe(r) \/ ReadReply(r) \/ ReplyLost(r)

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------------------
\* Properties.

TypeOK ==
  /\ now \in 0 .. MaxTime
  /\ owner \in Writers
  /\ wpc \in {"none", "waiting", "committed"}
  /\ acked <= version

\* A Latest read sees every write acknowledged before it started (what `Latest` promises today),
\* and at least what any read that finished before it started returned, through any isolate.
FreshReads == ~stale

Perms == Permutations(Readers)

\* While a write waits, no lease reaches past one lease length from when it started waiting, so
\* a write waits at most one lease length (plus a restart's or a seal's hold).
WriteWaitBounded ==
  wpc = "waiting" => leaseEnd[owner] <= waitSince + LeaseTicks

=============================================================================
