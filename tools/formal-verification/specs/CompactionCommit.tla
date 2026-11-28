--------------------------- MODULE CompactionCommit ---------------------------
(***************************************************************************)
(* What a compaction's commit may replace, for one shaledb database: the   *)
(* manifest's L0 SSTs and sorted runs, the scheduler's sorted-run ids, and *)
(* jobs the compactor stops tracking while their Workflow still runs.      *)
(*                                                                         *)
(* Code this models (packages/):                                           *)
(*  - lsm-core/src/size-tiered-compaction-scheduler.ts planCompactions:    *)
(*    with no L0 job running, the L0 SSTs go into a new run, one id above  *)
(*    every run and every running job's destination; otherwise a group of  *)
(*    consecutive free runs merges into its lowest id. So run ids come     *)
(*    back: a merge frees the ids above its destination, and later L0      *)
(*    compactions take them again.                                         *)
(*  - lsm-cloudflare/src/compactor.ts poll: a job is planned around the    *)
(*    jobs the compactor records as running. A job no progress read has    *)
(*    seen for compactionLeaseMs is finished (D94), and a missing Workflow *)
(*    instance at once (D103), while its Workflow may still be running: it *)
(*    leaves the record, and its sources are free to plan again.           *)
(*  - lsm-cloudflare/src/compaction-executor.ts prepare: the input SSTs    *)
(*    are the newest manifest's at the job's sources (L0 SSTs by id, runs  *)
(*    by run id), kept as SST ids (D86); each output step re-resolves them *)
(*    and stops when one is gone.                                          *)
(*  - lsm-core/src/manifest.ts commitCompaction, applied by                *)
(*    ManifestStore.update to the newest manifest (a pure edit; the CAS is *)
(*    ManifestCasFencing's): the job's sources must be in the manifest,    *)
(*    and (D140) its prepared input SSTs must be exactly the SSTs now at   *)
(*    those sources. It then removes the sources and adds the destination  *)
(*    run with the output.                                                 *)
(*                                                                         *)
(* An SST id names one immutable object and is never reused; a sorted-run  *)
(* id names a position the scheduler hands out again. The commit must      *)
(* decide on the first kind of name.                                       *)
(*                                                                         *)
(* One step is one awaited effect: a flush commit, a plan (the poll), a    *)
(* prepare, an output written, a commit (one manifest edit), the poll      *)
(* finishing a job it stopped seeing. A job slot that is done may start    *)
(* over as a new job (a new Workflow instance). Data is the set of flushed *)
(* writes an SST holds. Epochs and fencing are ManifestCasFencing's and    *)
(* CompactorObject's: one compactor epoch here.                            *)
(*                                                                         *)
(* Broken selects a deliberately broken variant (must fail):               *)
(*   "none"        the code as written                                     *)
(*   "runIdsOnly"  the commit checks that its sources' L0 SST ids and run  *)
(*                 ids are in the manifest, not which SSTs the runs hold   *)
(*                 (the code before D140)                                  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC

CONSTANTS
  Jobs,          \* job slots (Workflow instances at a time)
  MaxFlushes,    \* flushes into L0
  MaxUnseen,     \* jobs the compactor may stop seeing while they run
  MinL0Sources,  \* L0 SSTs an L0 compaction needs (minCompactionSources)
  MinRunSources, \* runs a merge needs (minCompactionSources)
  Broken

ASSUME Broken \in {"none", "runIdsOnly"}
ASSUME MinL0Sources >= 1 /\ MinRunSources >= 2

NoRun == -1

VARIABLES
  l0,        \* L0 SST ids in the newest manifest
  runs,      \* its sorted runs: a set of [id, ssts] (an id may repeat if the edit allowed it)
  data,      \* SST id -> the writes it holds
  nextSst,   \* the next SST id (ULIDs: never reused)
  flushes,   \* flushes so far; flush n writes write n
  record,    \* the jobs the compactor records as running
  unseen,    \* jobs it stopped seeing so far
  jpc,       \* job: "idle" | "planned" | "prepared" | "written" | "done"
  jL0,       \* the job's L0 sources (SST ids)
  jRuns,     \* its sorted-run sources (run ids)
  jDest,     \* its destination run id
  jIn,       \* its prepared input SSTs (SST ids, D86)
  jOut       \* its output SST id

vars == <<l0, runs, data, nextSst, flushes, record, unseen, jpc, jL0, jRuns, jDest, jIn, jOut>>
jobVars == <<jpc, jL0, jRuns, jDest, jIn, jOut>>

RunIds == {r.id : r \in runs}
SstsOfRun(i) == UNION {r.ssts : r \in {q \in runs : q.id = i}}
RunSsts == UNION {r.ssts : r \in runs}
LiveSsts == l0 \cup RunSsts
Visible == UNION {data[s] : s \in LiveSsts}
Max(S) == CHOOSE m \in S : \A x \in S : x <= m
Min(S) == CHOOSE m \in S : \A x \in S : m <= x

Init ==
  /\ l0 = {} /\ runs = {} /\ data = <<>> /\ nextSst = 1 /\ flushes = 0
  /\ record = {} /\ unseen = 0
  /\ jpc = [j \in Jobs |-> "idle"]
  /\ jL0 = [j \in Jobs |-> {}] /\ jRuns = [j \in Jobs |-> {}] /\ jDest = [j \in Jobs |-> NoRun]
  /\ jIn = [j \in Jobs |-> {}] /\ jOut = [j \in Jobs |-> 0]

\* An SST with the given writes, under the next id.
NewSst(writes) ==
  /\ data' = [s \in DOMAIN data \cup {nextSst} |-> IF s = nextSst THEN writes ELSE data[s]]
  /\ nextSst' = nextSst + 1

(* ----- The writer: a flush commits one L0 SST (commitL0Flush) ----- *)
Flush ==
  /\ flushes < MaxFlushes
  /\ NewSst({flushes + 1})
  /\ l0' = l0 \cup {nextSst}
  /\ flushes' = flushes + 1
  /\ UNCHANGED <<runs, record, unseen, jobVars>>

(* ----- The compactor's poll plans one job (planCompactions) ----- *)
BusyL0 == UNION {jL0[k] : k \in record}
BusyRuns == UNION {jRuns[k] \cup {jDest[k]} : k \in record}
\* One above every run and every recorded job's destination.
NewRunId == LET taken == RunIds \cup {jDest[k] : k \in record}
            IN IF taken = {} THEN 0 ELSE Max(taken) + 1
L0Rule == BusyL0 = {} /\ Cardinality(l0) >= MinL0Sources
\* Groups of consecutive free runs (any of them: the size rule picks among these).
RunGroups == {g \in SUBSET (RunIds \ BusyRuns) :
                /\ Cardinality(g) >= MinRunSources
                /\ \A i \in RunIds : (Min(g) <= i /\ i <= Max(g)) => i \in g}

Start(j, sl0, sruns, dest) ==
  /\ jpc' = [jpc EXCEPT ![j] = "planned"]
  /\ jL0' = [jL0 EXCEPT ![j] = sl0]
  /\ jRuns' = [jRuns EXCEPT ![j] = sruns]
  /\ jDest' = [jDest EXCEPT ![j] = dest]
  /\ jIn' = [jIn EXCEPT ![j] = {}]
  /\ jOut' = [jOut EXCEPT ![j] = 0]
  /\ record' = record \cup {j}

Plan(j) ==
  /\ jpc[j] \in {"idle", "done"}
  /\ IF L0Rule
     THEN Start(j, l0, {}, NewRunId)
     ELSE \E g \in RunGroups : Start(j, {}, g, Min(g))
  /\ UNCHANGED <<l0, runs, data, nextSst, flushes, unseen>>

(* ----- The job's Workflow ----- *)
\* The job leaves the compactor's record when it ends (the poll reads its outcome).
End(j) ==
  /\ jpc' = [jpc EXCEPT ![j] = "done"]
  /\ record' = record \ {j}

\* prepare: the newest manifest's SSTs at the job's sources, by L0 SST id and by run id.
Prepare(j) ==
  /\ jpc[j] = "planned"
  /\ IF jL0[j] \subseteq l0 /\ jRuns[j] \subseteq RunIds
     THEN /\ jIn' = [jIn EXCEPT ![j] = jL0[j] \cup UNION {SstsOfRun(i) : i \in jRuns[j]}]
          /\ jpc' = [jpc EXCEPT ![j] = "prepared"]
          /\ UNCHANGED record
     ELSE /\ End(j) /\ UNCHANGED jIn                   \* CompactionInputsChangedError
  /\ UNCHANGED <<l0, runs, data, nextSst, flushes, unseen, jL0, jRuns, jDest, jOut>>

\* writeOutput: resolvePreparedInputs, then one output SST with every input's writes.
Write(j) ==
  /\ jpc[j] = "prepared"
  /\ IF jIn[j] \subseteq LiveSsts
     THEN /\ NewSst(UNION {data[s] : s \in jIn[j]})
          /\ jOut' = [jOut EXCEPT ![j] = nextSst]
          /\ jpc' = [jpc EXCEPT ![j] = "written"]
          /\ UNCHANGED record
     ELSE /\ End(j) /\ UNCHANGED <<data, nextSst, jOut>> \* CompactionInputsChangedError
  /\ UNCHANGED <<l0, runs, flushes, unseen, jL0, jRuns, jDest, jIn>>

\* commitCompaction on the newest manifest.
SourcesPresent(j) == jL0[j] \subseteq l0 /\ jRuns[j] \subseteq RunIds
InputsExact(j) == jIn[j] = jL0[j] \cup UNION {SstsOfRun(i) : i \in jRuns[j]}
CommitAllowed(j) ==
  IF Broken = "runIdsOnly" THEN SourcesPresent(j) ELSE SourcesPresent(j) /\ InputsExact(j)

Commit(j) ==
  /\ jpc[j] = "written"
  /\ IF CommitAllowed(j)
     THEN /\ l0' = l0 \ jL0[j]
          /\ runs' = {r \in runs : r.id \notin jRuns[j]} \cup {[id |-> jDest[j], ssts |-> {jOut[j]}]}
     ELSE UNCHANGED <<l0, runs>>                      \* CompactionInputsChangedError
  /\ End(j)
  /\ UNCHANGED <<data, nextSst, flushes, unseen, jL0, jRuns, jDest, jIn, jOut>>

(* ----- The poll stops seeing a job that still runs (D94, D103) ----- *)
StopSeeing(j) ==
  /\ j \in record /\ jpc[j] \in {"planned", "prepared", "written"}
  /\ unseen < MaxUnseen
  /\ record' = record \ {j}
  /\ unseen' = unseen + 1
  /\ UNCHANGED <<l0, runs, data, nextSst, flushes, jobVars>>

Next ==
  \/ Flush
  \/ \E j \in Jobs : Plan(j) \/ Prepare(j) \/ Write(j) \/ Commit(j) \/ StopSeeing(j)

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------------------
\* Properties.

TypeOK ==
  /\ l0 \subseteq DOMAIN data /\ RunSsts \subseteq DOMAIN data
  /\ record \subseteq Jobs
  /\ jpc \in [Jobs -> {"idle", "planned", "prepared", "written", "done"}]

\* Every flushed write is readable from the newest manifest, whatever compactions committed,
\* late or not.
AckedDataVisible == 1 .. flushes \subseteq Visible

\* Each flushed write is in exactly one SST the manifest names: a commit replaces exactly the SSTs
\* it merged, so no version is read twice (a merge operand applied twice, D135).
EachWriteOnce ==
  \A w \in 1 .. flushes : Cardinality({s \in LiveSsts : w \in data[s]}) <= 1

\* No two sorted runs share an id.
RunIdsUnique == \A r, q \in runs : r.id = q.id => r = q

=============================================================================
